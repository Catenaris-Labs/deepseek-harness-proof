# 事件原子性与有界活性

共享模型把 Host 的行为切成一个个事件，并假设每个事件一步完成。本文逐项核对这一假设在两个层面是否成立，并列出对应的证据。

- **崩溃原子性**：一个逻辑操作写出的多条日志记录，崩溃后是否可能只有一部分落盘，冷恢复能否处理每个中间前缀。
- **交错原子性**：一个操作在读写共享状态之间是否有 `await`，其他请求能否插进来。

源码位置均指 `upstream/`（2e39e70 加 `evidence/baseline/fixes.series`）。

## 持久化给出的前缀

- `session.append` 只把事件放入内存缓冲，并启动最多 200ms 的定时器（`packages/session/session-persistence-jsonl/src/storage.ts` 的 `enqueueLive`）。定时器在之后的事件循环中整体取走缓冲（`drainBuffered` 中的 `buffered.splice(0)`）。因此，同一同步片段里的多次 append 一定落在同一批；中间隔着 `await` 的 append 可能分属不同批。
- JSONL 每批写入一次 `writeFile`，再调用一次 `fsync`（`session-persistence-jsonl/src/index.ts` 的 `appendLines`）。普通进程崩溃只会丢掉整批。
- JSONL 冷加载会恢复被截断末尾帧中已经完整的记录（同文件约 1130 行）。所以断电或系统崩溃后，最后一批可以只落盘任意数量的完整记录。默认 zstd 压缩下，可恢复的前缀受压缩块边界限制（见 `summary.md` 第 8 节）。
- SQLite 每批一个事务，崩溃时整批回滚。
- 冷启动执行 `persisted ++ interruptedTurnClosers(persisted)`，补出的记录作为一个普通批次追加（`packages/core/agent-loop/src/index.ts` 约 806–810 行）。这一批同样可能被截断，下次启动再补一次。

综合起来，JSONL 部署中**最终日志的每个记录级前缀**都可能是冷启动看到的状态，补记本身的每个部分前缀也是。

## 逐事件清单

“记录”列出操作写入的日志事件；“同步”表示这些记录之间没有 `await`。

| 模型事件 | 上游代码 | 记录 | 同步 | 崩溃截在中间时 | 交错 | 证据 |
| --- | --- | --- | --- | --- | --- | --- |
| `submit`（提交，含去重） | `session-controller/src/commands.ts` 的 `prompt`：`await admitPromptContent` 之后同步执行 `hasPromptRequest` 和入队 | 一条 `agent/inbox/spliced`（插入） | 是 | 单条记录，不可分 | 查重和入队在同一同步片段，两次同 ID 提交可线性化 | 单元 13 去重录制；前缀扫描；准入暂停时完成重试和新提交，5 种调度都等于“先完成的请求在前” |
| `claim`（领取） | `agent-loop/src/inbox.ts` 的 `claim`，由 `agent.ts` 的 `preStep` 调用 | 至多两条 splice：先移出 `next-step`，再移出 `next-turn`，都不带 `outcome` | 是 | 只有第一条时，`next-turn` 的消息仍在队列；修复版冷恢复把已领取的消息放回原队列 | 同步片段内完成 | 前缀扫描：修复版 0 次、原版 627 次 `claim-split`；session-cut 1416 组 |
| `recordUser`（写入用户消息） | `agent.ts` 的 `step`：领取之后经过工具解析、提示词组装和 `prepareRequest` 等多次 `await`，再追加 `user/message` | 一条 `user/message` | 与领取之间**不同步** | 领取已落盘、用户消息未落盘就是 bug 2 的窗口；修复版恢复，原版丢失 | 新提交、插话、重试和队列改插话都等于在写入之后到达；已领取的消息不在队列中，队列操作找不到它。普通 Web 停止在这一段到达时，原版丢失消息，修复版按原顺序放回各自队首（第 10 项） | 单元 21 双基线录制；前缀扫描；`accepted_prompt_delivered`；五个 await 点的中途插入测试，见下文 |
| `steer`（把排队消息改为插话） | `commands.ts` 的 `updateQueue`：`agent.inbox.remove` 后接 `agent.steer` | 两条 splice：带 `canceled` 的移除、插入 `next-step` | 是（同一批） | 只有移除落盘时消息丢失（bug 8）；只有截断的批次才会出现这个前缀 | 定位和两步修改在同一同步片段 | 插话冷恢复复现（未压缩与 zstd，双基线）；前缀扫描修复版 32 次、原版 27 次 `steer-split`；`SteerRecovery.lean` |
| 队列编辑、删除 | `inbox.ts` 的 `replace`、`remove` | 一条 splice | 是 | 单条记录 | 同步 | 前缀扫描 |
| 不保留队列的取消 | `agent.cancel` 清空队列并在内存中丢弃领取记录 | 已领取的输入没有单独的丢弃记录 | 同步 | 在 `turn/end` 之前崩溃仍可能被 #2 放回。可选补丁另加持久化回执 | 与普通 Web 停止分开验证 | [基线与候选补丁对照](../evidence/turns/unit17-stop-boundary/optional-discard/check.py) |
| `batch`（一批工具调用） | `agent.ts` 写 `assistant/message`；`tools/src/batch.ts` 每个调用先写 `tool/call`，`await` 执行后写 `tool/result` | 一条 `assistant/message`，每个调用一对 `tool/call` 和 `tool/result` | 调用与结果之间不同步 | 冷恢复为缺结果的调用补“未启动”或“结果未知” | 停止在执行中途到达，由 abort 信号处理 | 前缀扫描中 `tool-unanswered` 为 0；单元 32–34 录制；修复版在追加前拒绝重复 ID（单元 31 证书） |
| `answer`（审批） | `interaction/user-approval/src/index.ts` 的 `request`：写 `approval/asked`，`await decide`，再写 `approval/decided` | 两条 | **不同步** | 修复版冷恢复把未决审批记为 `cancelled`；原版不补（bug 6） | 停止、答复、拒绝、完成在等待期间的交错由 system-stop 60 种调度覆盖 | 前缀扫描：`approval-open` 修复版 0 次、原版 305 次；system-stop 双基线 |
| `stop`（停止） | `agent.ts` 的 `cancel` 触发 abort；回合循环结算剩余结果；保留队列时先写恢复 splice，再关闭已打开的步骤和回合 | 若干条，跨 `await` | 不同步 | 冷恢复补齐结果、步骤结束和回合结束 | 同上 | 前缀扫描中 `turn-open` 为 0；system-stop 双基线 |
| `restart`（冷恢复） | `agent-loop/src/index.ts` 约 806–810 行 | 补记作为一批追加 | 是 | 补记被截断后再次打开，结果与一次补全相同 | 打开期间持有写句柄 | 前缀扫描覆盖每个部分补记；`not-idempotent` 为 0 |
| 后台任务登记与结算 | `jobs/jobs-local/src/index.ts` 的 `recordSessionEvent` | `job/registered`、`job/settled` | 不同步（中间是任务运行） | 冷恢复没有任务记录的补记，日志留下未结算的登记 | 任务实时状态只在内存中 | 前缀扫描两版均出现 `job-unsettled`（第 9 项，见下文） |
| `commandWrite`（受限命令写文件） | 沙箱内的命令；写授权在启动时捕获 | 文件副作用，之后才有 `tool/result` | 不同步 | 文件已写、结果未落盘时，冷恢复补“结果未知” | 授权在启动时固定，之后撤销不影响该命令 | 单元 7 内核证书；`ProcessIO.lean` |
| `openFile`（文件交付） | `session-controller/src/media-references.ts` | 不写会话日志 | — | — | 修复版用实际读到的字节计算版本，替换发生在中间也不会让旧版本号返回新内容 | 单元 25 双基线证书；文件服务差分 |

## 前缀扫描

[`crash-prefix-sweep.ts`](../evidence/shared/crash-prefix-sweep.ts) 在原版和修复版的临时 Host 中各运行一次，读取 system-stop（60 种调度，父子两个会话）、插话冷恢复（6 种）和中途插入测试（60 种）三组真实 Web Host 测试导出的完整日志。对每个记录级前缀 P，它调用该基线自己的 `openTurnClosers` 和 inbox 投影，得到冷启动结果 R；再对 P 加上补记的每个部分前缀做第二次冷恢复。然后检查：

- 没有未结束的回合；
- 每个 `approval/asked` 都有 `approval/decided`；
- 每个声明的工具调用在同一回合、同一步骤内都有结果；
- 再打开一次不会产生新的补记，部分补记再打开的结果与一次补全相同；
- 每条已受理的消息都在某个队列或用户历史中，除非完整日志表明用户有意删除了它（带 `canceled` 的移除，之后没有再插入）；
- 每个 `job/registered` 都有 `job/settled`。

| 基线 | 日志 | 前缀 | 冷启动 | `steer-split` | `claim-split` | `approval-open` | `job-unsettled` | `cancel-claim` | 其他 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 修复版 | 186 | 3610 | 9187 | 32 | 0 | 0 | 11 | 0 | 0 |
| 原版 | 186 | 3550 | 8319 | 27 | 627 | 305 | 10 | 200 | 0 |

检查脚本按基线限定允许出现的类型：修复版只允许 `steer-split` 和 `job-unsettled`。原版另外允许 `claim-split` 和 `approval-open`，及 `cancel-claim`，本次实测 200 次（第 10 项）。每种允许的类型都必须至少出现一次，否则说明扫描没有覆盖到对应路径；任何其他违反都会让 `check.sh` 失败。

**未成对的任务审计记录（第 9 项）。** 任务登记之后、结算之前崩溃，冷恢复不补结算，日志里留下一条永远不会结束的登记。这两种事件在上游类型注释中标为仅用于日志（log-only），生产代码不从它们重建运行状态，任务的实时状态只存在内存中。因此重启后界面和模型都不会看到一个卡住的任务，影响限于审计记录，性质与 bug 6 相同。`summary.md` 把它记为第 9 项，严重度低，未报告给上游。

## 中途插入测试

上表中读写共享状态之间隔着 `await` 的操作，需要检查其他请求在中途到达时的结果。[`await-interleavings.e2e.ts`](../evidence/shared/await-interleavings.e2e.ts) 在真实 Web Host 组合中让目标消息停在一个 `await` 点，期间依次完成若干请求，再放行；结算后记录两个队列、已写入的用户消息、回合结束原因、各请求的回执，以及之后用原 `requestId` 重试的结果。

- **暂停点。** 领取与写入 `user/message` 之间的五个 `await`：`tools.resolve`、`systemPrompt.assemble`、`agent/pre-step`、`agent/request`、`llm.prepareCall`（`agent.ts` 的 `preStep` 与 `prepareRequest`）。另有提交准入中的 `admitPromptContent`，它位于去重检查之前。
- **插入的请求。** 每个窗口暂停点 11 种组合：无、停止、新提交、插话提交、同 ID 重试、把已领取的目标改为插话、新提交后改插话，以及停止与新提交、重试、插话的四种组合。准入暂停点 5 种：无、重试、新提交、停止、新提交后重试。共 60 种调度。
- **比较。** [`AwaitWindow.lean`](../lean/model/Model/AwaitWindow.lean) 用共享会话模型的迁移重放同一调度，Lean 与真实结果逐项一致；两版恰在 25 种窗口内停止调度上不同。模型另把同一组请求放到领取之前或写入之后，作为两个原子顺序。

| 调度 | 数量 | 真实结果 | Lean 定理 |
| --- | ---: | --- | --- |
| 窗口内不含停止 | 30 | 等于“其他请求在写入之后到达” | `window_without_stop_linearizes` |
| 窗口内含停止 | 25 | 原版丢失目标消息；修复版恢复目标，等于领取之前停止（第 10 项） | `stop_in_window_loses_target`、`stop_in_window_not_linearizable` |
| 准入暂停 | 5 | 等于“先完成的请求在前”，同 ID 只受理一次 | `admission_retry_admits_once` |
| 修复版的窗口请求组合 | 11 | 取消时把已领取输入放回原队列，全部可线性化；含停止时等于停止在领取之前 | `restoring_cancel_linearizes`、`restoring_cancel_is_cancel_before_claim` |

每版的 60 份日志也进入前缀扫描。修复版在第一个结束记录之前按原队列写恢复 splice。若只写完一条队列的恢复就崩溃，冷恢复按重新插入的消息 ID 排除已恢复条目，只补另一条队列。

## 有界活性

[`Liveness.lean`](../lean/model/Model/Liveness.lean) 中的四条性质都写成“触发之后，环境给出指定集合中的一个事件，就进入好状态，并且之后的事件不会离开它”。它们不保证环境一定会给出这样的事件：模型流可能不返回，用户可能不答复。

| 性质 | 触发与界限 | 修复版定理 | 原版 | 实测证据 |
| --- | --- | --- | --- | --- |
| 已受理的消息会被交付 | 任意领取、重试和重启序列后再重启一次：消息在队列或已记录；再经过一次正常回合（领取、写入用户消息），一定已记录 | `accepted_prompt_delivered` | `original_claim_never_delivered`：领取后重启，之后无论发生什么都不会交付 | 前缀扫描；单元 21、session-cut |
| 待定审批会有决定 | 答复、停止所属调用、重启，任一发生即有决定；决定之后任何事件都不改变它 | `pending_approval_decided`、`decision_is_final` | `original_restart_leaves_approval_pending` | 前缀扫描；system-stop |
| 停止后调用会结束 | 停止后，下一次完成或重启使调用进入 `aborted`，发出的通知是中止通知；终态不再改变 | `stopped_call_ends`、`terminal_is_final` | 两版相同 | system-stop 60 种调度，每种都检查至多一条通知 |
| 后台任务会进入终态 | 结算或重启后一步进入终态，之后的写入和结算都不改变它 | `job_settles`、`settled_job_is_final` | 两版相同 | detached-job 录制 |

插话这一条路径不满足第一条性质，它对应 bug 8，由 `removed_loses_prompt_on_retry` 单独描述。第一条性质要求一次正常回合；在领取之后被停止的回合不是正常回合，原版的结果由 `stop_in_window_loses_target` 描述，修复版由 `restoring_cancel_is_cancel_before_claim` 描述。

## 范围与限制

- 前缀扫描只覆盖上述 126 个场景实际产生的日志，不是对所有可能日志的穷举。
- 每个会话的前缀是独立取的。不同会话可能停在不同前缀，跨会话的组合没有检查；各会话分别冷恢复后，跨会话的通知只依赖各自已关闭的回合。
- 日志在关闭 Host 之前导出，关闭过程中追加的记录不在扫描范围内。
- 交错原子性的证据来自三类：读写共享状态的片段内没有 `await` 的操作，依据 JavaScript 单线程执行可线性化；领取到写入和提交准入由上面的中途插入测试在每个 `await` 点覆盖；审批、工具执行和停止由 system-stop 的 60 种调度覆盖。插入的请求是列出的有限组合，不是对所有交错的穷举。
- SQLite 后端只用插话测试验证了事务回滚，没有做前缀扫描，因为它不会暴露批内前缀。
