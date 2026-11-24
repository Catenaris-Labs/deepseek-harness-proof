# 验证总结 · 内部记录

对象：DeepSeek Harness，提交 `2e39e70496aa02986ca6a820c5d497e816b69d7e`（`0.2.2-rc.5`）。下文的代码链接都指向这个提交。修复版基线是该提交加上 [`fixes.series`](test-support/fixes.series) 中的九个补丁。

本文分两部分。第一部分说明 Lean 证明了什么，以及这些证明通过哪些证据接到真实实现上。第二部分列出我们写下的规格中，在真实实现上不成立的 9 处，也就是本项目发现的实现问题。这些结论都没有报告给上游。

阅读时请注意一个区别：Lean 定理证明的是模型的性质。模型和 TypeScript 实现之间没有等价性证明，两者的对应靠真实录制、内核证书和组件差分在有限输入上确立。第二部分的每一处，都是在真实实现上观察到违反规格的运行。

---

## 一、Lean 证明了什么

### 规模

54 个 Lean 工程共 5,514 个定理常量，只依赖 Lean 的三个标准公理，没有 `sorry`。其中单元中手写的定理 733 条，共享模型 139 条。173 条状态机精化和 33 条函数精化全部证完；函数精化都经过检查，没有一条两边按定义直接相等。[公理与身份检查](test-support/check-lean-models.py) · [覆盖清单](docs/LEAN-MODEL-COVERAGE.md)

### 证明怎样接到实现上

- **模型分层连通。** 多会话日志 → 单会话 → 服务层 → 进程 I/O，各层之间都有投影或精化。173 条状态机精化中，61 条以任意会话事件为输入；58 条只接受指定事件的，各有任意 Host 事件重放定理；50 条组件精化，各有“替换后整个 Host 状态相等”的定理。覆盖检查强制要求这些配套定理。
- **真实录制。** 原版和修复版各一遍，每边 2,909 条序列、16,785 个检查点，全部与对应版本的模型语义一致。
- **内核证书。** 单元 1、5、7、8、21、23、25、31 在各自整个有限输入域上，把真实输出写成 Lean 函数，由内核逐项证明等于模型语义；有问题的单元对两个版本各出一份。
- **组件差分与崩溃前缀扫描。** Lean 与 TypeScript 的组件差分全部一致。崩溃前缀扫描用两个版本各自的冷恢复，打开 126 份真实 Host 日志的每个记录前缀。

### 按主题

| 主题 | 证明的性质（模型中对任意输入成立） | 关键定理 | 与实现的对照 |
| --- | --- | --- | --- |
| 工具调用关卡 | 拒绝和取消不可推翻；守卫只会收紧，顺序无关；ask 必须得到批准；未知工具不会运行 | `deny_is_final`、`cancel_is_final`、`guards_only_narrow`、`guard_order_irrelevant`、`ask_needs_grant`、`unknown_never_runs`（[单元 1](gate/unit1-gate/lean/Unit1.lean)） | 21,000 个输入的内核证书 |
| 可见性 | 自己注册的工具优先；限制只会收窄且顺序无关；步骤快照只放行快照时可见的定义 | `own_wins`、`restrict_narrows`、`restrict_order`、`snap_sound`（[单元 2](gate/unit2-visibility/lean/Unit2.lean)） | 89,063 条合法序列穷举 |
| 代码模式（PTC） | 只有 `run_code` 能运行程序；未绑定、被隐藏或已取消的子调用不会运行；缺少任一层同意时不执行 | `only_run_code_runs_programs`、`unbound_never_runs`、`aborted_never_runs`、`missing_child_consent_prevents_perform`（[单元 3](gate/unit3-ptc/lean/Unit3.lean)） | 7,488 个输入穷举 |
| 调用身份 | 冻结执行字段后，实际执行、日志与观察者看到的是同一个调用 | `ran_as_logged`、`observed_as_logged`（[单元 4](gate/unit4-args/lean/Unit4.lean)）、`frozen_dispatch_agrees_with_journal`（[共享模型](model/Model/SessionExecution.lean)） | 256 种插件动作穷举 |
| 沙箱与会话隔离 | 受限执行出错时不放行；其他会话的状态不受影响；撤销最后一项授权后拒绝写入 | `restricted_fault_never_runs`（[单元 6](isolation/unit6-sandbox-failure/lean/Unit6.lean)）、`other_session_unchanged`、`last_revocation_denies`（[单元 7](isolation/unit7-session-isolation/lean/Unit7.lean)） | 21 个沙箱用例；24 种配置的内核证书 |
| 网络 | 连接成功当且仅当已授权；移除端口不会放宽；代理转发需要调用运行、命令已启动、端口在白名单、资源匹配四者同时成立 | `connection_iff_authorized`、`removing_ports_never_widens`（[单元 8](isolation/unit8-network-isolation/lean/Unit8.lean)）、`forwarded_iff`（[服务定理](model/Model/ServiceLaws.lean)） | 80 种 Seatbelt 配置的内核证书（macOS） |
| 受限写入 | 只有经过审批、仍在运行、写入根目录在启动时已授予的命令才能写文件 | `write_changes_require_approved_runner`、`approved_write_then_download`（[服务定理](model/Model/ServiceLaws.lean)） | 单元 7 真实写入 |
| 审批 | 执行必须有批准；取消后保持取消；第一次决定生效且不再改变；多层 PTC 必须逐层同意 | `execution_requires_approval`、`cancelled_stays_cancelled`（[单元 5](approval/unit5-approval-binding/lean/Unit5.lean)）、`decision_is_final`（[有界活性](model/Model/Liveness.lean)）、`ordered_grants_enable_write`、`missing_level_blocks_write`（[协议](model/Model/Protocols.lean)） | SDK 576 组录制；单元 5 内核证书 |
| 队列与回合 | 领取幂等；已删除的项不会被领取；插话移入下一步，只被领取一次 | `claim_is_idempotent`、`removed_item_cannot_be_claimed`、`steer_then_step_claims_original_once`（[单元 14](turns/unit14-queue-claim/lean/Unit14.lean)） | 496 组录制 |
| 冷恢复 | 恢复后未决审批记为取消、未启动的卡保留工具名和参数；重启两次等于重启一次 | `restart_closes_pending_and_restores_header`、`restart_twice`（[会话](model/Model/Session.lean)） | 恢复 180 组、会话断点 1,416 组；单元 21、23 内核证书 |
| 子代理与停止 | 停止的子调用拒绝迟到结果；被停止的调用即使 ID 被复用，之后也不能写文件、转发或接受有副作用的信号；任意深度的 PTC 子调用父子关系正确 | `stopped_child_rejects_late_results`（[系统](model/Model/System.lean)）、`stopped_occurrence_survives_reuse`（[复用](model/Model/RetiredCall.lean)）、`retired_suffix_has_no_command_effect`、`retired_surface_refuses`、`spawned_path_preserves_lineage` | Host 停止 60 种调度（两个版本一致） |
| 工具卡 | 按“轮、步、ID”区分的卡片，ID 复用时两次调用都保留；迟到的旧结果不影响新调用 | `occurrence_preserves_both`（[卡片](model/Model/Cards.lean)）、`stale_suffix_preserves_new_occurrence`（[会话](model/Model/Session.lean)） | 卡片 176 组、卡头 4 组 |
| 文件交付与进程 I/O | 只交付已发布清单中的字节；已打开的句柄在替换后仍返回原内容；TCP 字节守恒，读到 EOF 时已收齐 | `opened_bytes_come_from_manifest`、`revoke_and_replace`（[服务定理](model/Model/ServiceLaws.lean)）、`inode_survives`、`bytes_conserved`、`peer_at_eof_has_all_bytes`（[进程](model/Model/ProcessIO.lean)） | 文件服务差分（真实 SHA-256）；描述符 720 种、进程 I/O 720 种调度；单元 25 内核证书 |
| 跨层与交错 | 多会话日志投影到系统模型；执行器阶段、端口、PTC token 在任意事件交错下等于独立计算的值；信号是否被接受只取决于调用目录 | `journal_projects_to_system`（[投影](model/Model/JournalSystem.lean)）、`runner_after_trace`、`ports_after_event`、`tokens_after_trace`（[交错](model/Model/SessionInterleavings.lean)）、`admission_reads_directory`（[完整会话](model/Model/FullSession.lean)） | 由上面各项的录制和差分覆盖 |
| 有界活性 | 已受理消息在重启后经一次正常回合即被记录；答复、停止或重启使待定审批有决定；停止的调用在下次完成或重启时结束；任务结算或重启后进入终态 | `accepted_prompt_delivered`、`pending_approval_decided`、`stopped_call_ends`、`job_settles`、`settled_job_is_final`（[有界活性](model/Model/Liveness.lean)） | 崩溃前缀扫描；system-stop；后台任务录制 |

### 证明不包括什么

- **模型与实现的等价性。** 没有证明 Lean 模型等价于完整的 TypeScript 实现；对应关系由上述有限输入上的证据确立。
- **事件原子性。** 模型假设每个事件一步完成。逐事件清单和崩溃前缀扫描检查了这一假设；插话不满足它，见第二部分第 8 处。[事件原子性](docs/EVENT-ATOMICITY.md)
- **环境。** 编译器、Node、操作系统、文件系统和 Lean 内核本身的正确性；Linux 和 Windows 沙箱后端没有部署证书。[信任基础](docs/TRUST-BASE.md)
- **范围之外的子系统。** 上下文压缩、模型流的内容与时序、远程访问与 SSH、设置、除调用身份以外的插件行为、Windows PowerShell 工具。
- **前提条件。** 日志到系统的投影假设公开 ID 等于工具调用 ID、同一会话内审批票据唯一、领取来自同一个 inbox。
- **活性的环境义务。** 有界活性不保证环境最终会给出触发事件，例如模型流不返回、用户不答复。

---

## 二、没能证明的：实现上不成立的规格（9 处）

下表每一行是一条我们写下的规格。在原版（`2e39e70`）真实实现上，都观察到了违反它的运行。前 7 处有补丁：修复后的模型证明了这条性质，修复版实现也通过了同一组检查。第 8、9 处在两个版本上都还不成立。

| # | 应当成立的性质 | 实现中的反例 | 修复后的定理与实测 | 严重度 | 状态 |
| --- | --- | --- | --- | --- | --- |
| 1 | 同一批工具调用的日志总能读回 | 批内 ID 重复时两个工具都执行，之后会话打不开（`original_duplicate_breaks_readback`） | `reject_entire_duplicate_batch`、`admitted_batch_is_readable`；单元 31 两版内核证书 | 高 | 有补丁 |
| 2 | 已受理的消息在崩溃恢复后仍会交付 | 领取后、写入历史前崩溃，消息丢失，同 ID 重试被去重（`original_loses_claim_on_retry`、`original_claim_never_delivered`） | `repaired_preserves_prompt`、`accepted_prompt_delivered`；恢复录制 60/180 处两版不同，前缀扫描 0 对 42 | 中 | 有补丁 |
| 3 | 冷加载后，未启动的工具卡保留工具名和参数 | 卡头为空，看不出哪个调用没运行 | `restart_closes_pending_and_restores_header`；卡头录制 2/4 处两版不同 | 中低 | 有补丁 |
| 4 | 每次调用对应一张独立的工具卡 | 调用 ID 复用时两张卡合成一张（`raw_key_overwrites_first`、`reused_card_rows`） | `occurrence_preserves_both`、`stale_suffix_preserves_new_occurrence`；卡片录制 136/176 处两版不同 | 中低 | 有补丁 |
| 5 | 实际执行、日志与观察者看到的是同一个调用 | 插件可以改写工具名和参数，256 种组合中 170 种不一致（`original_dispatch_can_disagree`） | `frozen_dispatch_agrees_with_journal`、`ran_as_logged` | 低 | 有补丁，但不在修复版基线中 |
| 6 | 崩溃时待定的审批会得到决定 | 日志里永远缺这条决定（`original_leaves_ask_open`、`original_restart_leaves_approval_pending`） | `pending_approval_decided`；前缀扫描 0 对 305 | 低 | 有补丁 |
| 7 | 版本链接只返回该版本的内容 | 先查版本、后读内容，旧链接在替换后得到新内容（`send_after_replace` 的原版分支） | `send_after_replace` 的快照分支；单元 25 两版内核证书 | 低 | 有补丁 |
| 8 | 在任意崩溃前缀下，插话之后的消息仍在某个队列中 | 被截断的批次只留下移除记录，消息丢失，同 ID 重试不重新入队（`removed_loses_prompt_on_retry`） | 候选设计 `atomic_move_survives_restart`；两版共 78 次真实冷启动与模型一致 | 中低 | 两版均可复现 |
| 9 | 每个任务登记都有对应的结算记录 | 任务运行期间崩溃，冷恢复不补结算（前缀扫描的 `job-unsettled`） | 只有候选修复；修复版 11 次、原版 10 次冷启动 | 低 | 两版均可复现 |

严重度看两点：后果多重，触发是否需要罕见条件。按影响分三类：#1 会导致会话打不开；#2 和 #8 会丢失已受理的用户消息，其中 #2 只需进程崩溃，#8 需要存储层的撕裂写入；#3、#4 只影响界面，日志本身正确；#5、#6、#7、#9 违反文档承诺，未观察到实际危害，其中 #6 和 #9 只影响审计记录。

**背景。** 下文的「通俗地说」都基于同一个前提：DeepSeek Harness 是 AI 和真实世界之间的中间人。AI 提出「我要运行某个工具」，Harness 负责检查、征求用户同意、真正执行，并把每一步记进会话日志；网页界面根据日志显示给用户看。

### 1. 同一批工具调用里 ID 重复，会话日志读不回来

**通俗地说。** 服务员一次接了两道菜，两张单子都写成了「3 号桌」。厨房照做了两道菜，账本也记了两笔。第二天会计翻账本，看到同一个编号出现两次，认定账本被篡改，整本拒绝打开。Harness 写日志时不查编号重复，读日志时却把重复当成损坏，结果写出了一份连它自己都读不回来的日志。

**现象。** 模型一次返回两个工具调用，二者的调用 ID 相同。Harness 照常执行两个工具，也把两条结果写进日志。之后读取这个会话时，读取器抛出 `SessionPersistenceCorruptionError`，会话无法打开。

**原因。** 写入端和读取端的规则不一致。
- 写入端：AgentLoop 拿到模型的调用列表后直接执行，没有检查 ID 是否重复。[agent.ts#L592](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L592)
- 读取端：v4 格式校验规定，一条助手消息里不能出现两个相同的调用 ID，遇到就报错 `assistant/message repeats advertised tool call`。[relationships.ts#L160](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-format-v3-to-v4/src/relationships.ts#L160)

也就是说，Harness 自己会写出自己认为损坏的日志。不同步骤之间复用已结算的 ID 是允许的，读取端会放行。

**触发条件。** 模型（或模型服务）在同一批里返回重复 ID。这取决于供应商，但 Harness 不应假设模型输出一定合法。

**修复。** 在执行之前检查整批 ID。有重复就不执行任何工具，把这次输出记为失败尝试，以 `INVALID_RESPONSE` 结束本轮。[fix-duplicate-tool-batch.diff](agents/unit31-same-turn-calls/fix-duplicate-tool-batch.diff)

**实测。** 修复前：`A,A` 正序、反序完成，两个工具都执行，会话读不回。修复后：`A,A`、`A,B,A`、`B,A,A` 都在执行前被拒绝，日志可读；两个合法对照正常。Chrome 5/5。

```sh
DSH_UNIT31_BASELINE=1 ./agents/unit31-same-turn-calls/run.sh --reporter verbose   # 修复前，通过即表示复现
./agents/unit31-same-turn-calls/run.sh --reporter verbose                         # 修复后
```

**复核意见：确认。** 写入端无检查、读取端拒绝，两处代码都已核对。

### 2. Host 崩溃弄丢已取走、未写入历史的用户消息

**通俗地说。** 你把一封信交给前台。前台把信从收件筐里拿出来、正准备登记进册子时，突然停电了。来电后，收件筐里没有这封信，登记册里也没有。你打电话问「我的信收到了吗」，前台查到当初的接收记录，回答「收到了」，但这封信再也没人处理。

**现象。** 用户发了一条消息。Agent 开始新一轮时把它从待办队列取走（claim），但还没写进会话历史（`user/message`）时，Host 崩溃了。重启后：
- 旧一轮被标成 `interrupted`，待办队列是空的，历史里也没有这条消息；
- 客户端用同一个 `requestId` 重发，服务端返回 `accepted: true`，但不会重新入队；
- 这条消息从此不会被执行，界面上也看不到。

**原因。**
1. 取走消息会立即写一条日志（`agent/inbox/spliced`，删除该消息）。[inbox.ts#L108](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/inbox.ts#L108)
2. 取走之后到写入 `user/message` 之间，还要异步做几件事：解析工具集、组装系统提示词、运行 `agent/pre-step` 钩子。[agent.ts#L293](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L293) 日志每 200 ms 批量落盘一次（[storage.ts#L37](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-persistence-jsonl/src/storage.ts#L37)），所以只要这段异步工作超过 200 ms（例如 MCP 工具列表较慢），「已取走」就可能先落盘，`user/message` 却还没有。
3. 崩溃恢复只补工具结果和轮次结束标记，不会把取走的消息放回队列。[repair.ts#L53](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/repair.ts#L53)
4. 去重逻辑从历史里的入队记录认出这个 `requestId`，于是直接返回已受理。[commands.ts#L348](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L348) · [commands.ts#L392](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L392)

**上游可能的反驳。** session-controller 的 README 写着「受理只代表已插入队列，不代表执行或完成」。所以上报时的重点不是「accepted 却没执行」，而是**用户输入在崩溃后无声消失**，而且没有任何途径恢复。恢复逻辑已经为工具调用补「结果未知」，对用户消息却什么也不做，这一点不一致。

**修复。** 崩溃恢复在关闭中断的轮次之前，把「已取走但没有写成 `user/message`」的消息按原 ID 放回队列。已写入或已被显式取消的消息不动。如果恢复只写了一半，下次恢复能识别，不会重复插入。[fix-claimed-prompt.diff](recovery/unit21-host-crash-recovery/fix-claimed-prompt.diff)

**实测。** 用屏障让 Host 停在「已取走、未写入」处，刷盘后 `SIGKILL`，再用同一目录启动。修复后原消息恰好执行一次，只有一条 `user/message`；真实 Host 5/5。

```sh
(cd upstream && pnpm run build:artifacts)
DSH_UNIT21_EXPECT_CLAIM_LOSS=1 ./recovery/unit21-host-crash-recovery/run.sh -t 'recover a claimed prompt'   # 修复前
./recovery/unit21-host-crash-recovery/run.sh --reporter verbose                                             # 修复后
```

**复核意见：确认。** 窗口真实存在，长度取决于异步准备阶段是否超过 200 ms 的批量间隔；需要进程崩溃（正常退出会先刷盘）。

### 3. 冷加载时，「未启动」工具卡没有工具名和参数

**通俗地说。** 待办清单上写着「打电话给张三」，还没打就被打断了。事后翻记录，只剩一条「未完成」，看不出是给谁打电话、要说什么。其实这些信息就写在当初的计划里，界面只是没去读。

**现象。** 模型声明了一个工具调用，但工具还没开始执行时，Host 崩溃。恢复时 Harness 给它补一条 `TOOL_NOT_STARTED` 结果。之后打开或刷新页面，这张卡的工具名为空，也看不到参数。

**原因。** 工具卡的标题信息（名字、参数）只从 `tool/call` 事件读取，不读 `assistant/message` 里的声明。未启动的调用没有 `tool/call`，所以只剩下结果，名字是 `''`，参数为空。[tool.ts#L100-L110](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/src/client/conversation-nodes/tool.ts#L100-L110) · [tool.ts#L282](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/src/client/conversation-nodes/tool.ts#L282)

**范围比原记录更大。** 原记录只说「同轮两步」的场景。按代码，任何冷加载的 `TOOL_NOT_STARTED` 卡都会缺字段。会话分叉（fork）时，如果切点处有已声明、未启动的调用，也会补同样的结果（[fork.ts#L29](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/fork.ts#L29)），所以分叉出的会话也会出现这种卡。分叉这条路径是按代码推出的，没有实测。

**修复。** 对没有 `tool/call` 的 `TOOL_NOT_STARTED` 结果，从同一步的助手消息里按调用 ID 找到声明，读出工具名和参数。[fix-unstarted-card-head.diff](recovery/unit34-unstarted-step/fix-unstarted-card-head.diff)（只需其中 `tool.ts` 部分）

**实测。** 用两个不同 ID 的两步场景，在干净的原版上能单独复现缺字段；只打这个补丁后，第二张卡显示 `unit32_probe / ARG_FRESH` 和「未启动」，刷新后一致。若两步复用同一 ID，还会叠加 #4 的合卡问题，单打此补丁不够。

**复核意见：确认。**

### 4. 调用 ID 被复用时，两张工具卡合成一张

**通俗地说。** 快递柜按取件码存包裹。昨天一个包裹用了取件码 1234，今天另一个包裹又分到 1234。柜子系统只认取件码，于是把今天的包裹放进了昨天的格子，昨天那个包裹的记录被覆盖了。日志里两次调用记得清清楚楚，只是界面只按编号找卡片。

**现象。** 两种场景，根因相同：
- **跨轮复用**（单元 30）：子 agent 第一轮的调用被取消，第二轮用同一个 ID 调用并成功。页面只显示一张卡，位置在第一轮，内容却是第二轮的结果。
- **同轮分步复用**（单元 31②）：同一轮里，第一步调用 A 成功，第二步用同一个 ID 调用 B 失败。页面只剩 B 的失败卡，A 的成功卡不见了。

会话日志本身是对的，两条结果都在。只是界面显示错了。

**原因。** Web 界面按「会话 + 调用 ID」找工具卡；遇到相同 ID，就把后来的事件并进已有的卡。[tool.ts#L304](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/src/client/conversation-nodes/tool.ts#L304) · [assembler.ts#L661](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/src/client/conversation/assembler.ts#L661) 而日志格式允许在上一个调用结算后复用 ID（[relationships.ts#L178](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-format-v3-to-v4/src/relationships.ts#L178)），所以这是合法输入。

**触发条件。** 模型复用调用 ID。有些供应商的 ID 是按批内序号生成的（如 `call_0`），容易复用。

**修复。** 工具卡按「轮号 + 步骤号 + 调用 ID」配对。
- 跨轮：[fix-web-tool-card-turn.diff](agents/unit30-child-rewake/fix-web-tool-card-turn.diff)，可直接应用于原版，Chrome 5/5。
- 同轮分步：[fix-web-tool-card-step-standalone.diff](agents/unit31-same-turn-calls/fix-web-tool-card-step-standalone.diff)，可直接应用于原版，已包含跨轮所需的公共部分，Chrome 2/2。

```sh
DSH_UNIT30_EXPECT_CARD_MERGE=1 ./agents/unit30-child-rewake/run.sh --reporter verbose   # 跨轮，修复前
./agents/unit30-child-rewake/run.sh --reporter verbose                                  # 跨轮，修复后
```

**复核意见：确认。** 两个场景是一个根因，建议合成一个 issue，各附最小复现。

### 5. 插件能改写工具名和参数，执行与日志不一致

**通俗地说。** 你签了一张写着「转账给张三」的单子，银行存档的也是「转账给张三」。但单子在柜台之间传递时，有人把收款人改成了李四，银行就照着改过的单子转给了李四。存档里永远是张三，钱却到了李四那里。这里改单子的是插件，相当于银行的内部员工，所以这不是外人能利用的漏洞，而是文档承诺的规矩代码没有真正执行。

**现象。** 一个 `tools/execute` 包装插件把 `exec.name` 从 `echo` 改成 `other`。日志里记的是 `echo`，实际执行的是 `other`，`tools/result` 观察者看到的也是 `other`。改写 `exec.arguments` 同理：日志是 `hi`，执行的是 `evil`。在 `tools/pre-execute` 里改名同样生效。

**原因。** 执行对象是普通 JS 对象，TypeScript 的 `readonly` 在运行时不起作用。参数内容被冻结了，但 `arguments` 和 `name` 这两个属性本身可以整体替换。[pipeline.ts#L158](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L158) 真正执行时又按 `exec.name` 重新查找工具。[pipeline.ts#L277](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L277)

**违反的文档。** 「参数不能改写，因为历史、审计、UI 和执行必须一致」（[tools.md#L572](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L572)）；「包装层只能改 `exec.signal`，调用身份不可变」（[tools.md#L782](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L782)）。

**为什么严重度低。** 需要已加载的进程内插件，而插件本来就是被信任的代码，这不是一个安全边界。问题在于文档承诺的不变量在运行时不成立。

**修复。** 创建执行对象时把 `name` 和 `arguments` 设成不可写。[fix-freeze-identity.diff](gate/unit4-args/bugs/fix-freeze-identity.diff) smh 穷举的 256 组输入里，原版有 170 组与规格不符，打补丁后全部消失。只覆盖这两个字段；`callId`、`agent`、`toolSet` 同样可写（见单元 37），但还没证明改它们会造成错误分派。

```sh
cd gate/unit4-args
echo '{"id":1,"input":{"pre":"keep","guard":"keep","wrapper":"replaceName","post":"keep"}}' \
  | ../upstream/node_modules/.bin/tsx --tsconfig ../upstream/tsconfig.json probe.ts
# 输出里 executedTool 为 other，loggedTool 为 echo
```

**复核意见：确认，本次重新运行过上面的命令。**

### 6. 崩溃时待批的审批，日志里永远缺「决定」

**通俗地说。** 请假单递上去，领导还没批，公司就停电了。来电后这张单子作废了，不会被批准，也不会被执行，这是对的。但档案里只有「已提交」，永远没有「已批准」「已驳回」或「已作废」，查账的人会觉得流程没走完。

**现象。** 工具在等用户审批时 Host 崩溃。重启后，旧的批准答复被正确拒绝，工具也没执行；但日志里那条 `approval/asked` 再也没有配对的 `approval/decided`。

**违反的文档。** 事件定义写着每个 `approval/asked` 后面「总会」跟一条 `approval/decided`，「每个请求恰好一条」。[persistence-catalog.md 中的 approval/decided](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/persistence-catalog.md#approvaldecided--log-only)

**原因。** 崩溃恢复只补工具结果和轮次结束标记，不处理审批。[repair.ts#L53](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/repair.ts#L53)

**为什么严重度低。** 只是审计记录不完整。安全行为是对的：旧批准不能放行任何调用。

**修复。** 恢复时为没有配对的 `approval/asked` 按原 ID 补一条 `approval/decided: cancelled`；已有的决定不动，重复恢复不会重复补。[fix-pending-approvals-standalone.diff](approval/unit23-approval-host-crash/fix-pending-approvals-standalone.diff)（这份补丁可直接用于原版；仓库里另一份 `fix-pending-approvals.diff` 依赖 #2 的补丁）。Chrome 2/2，Session 恢复测试 33/33。

```sh
DSH_UNIT23_EXPECT_APPROVAL_GAP=1 ./approval/unit23-approval-host-crash/run.sh --reporter verbose   # 修复前
./approval/unit23-approval-host-crash/run.sh --reporter verbose                                    # 修复后
```

**复核意见：确认，严重度低。**

### 7. 文件被替换时，旧版本链接返回新内容

**通俗地说。** 图书馆的书带版本号。你借「第 1 版」，管理员先查目录确认是第 1 版，转身去书架拿书时，书已经被换成了第 2 版，他就把第 2 版给了你，封皮上还贴着「第 1 版」。不过书一旦换了版，借第 1 版本来就会被引导去拿第 2 版，所以你最终拿到的内容没有区别，只是标签贴错了。

**现象。** 文件链接带版本号 `v`，响应头是「一年内不变」（`immutable`）。如果在 Host 检查完版本号、读取文件之前，文件被替换，旧版本链接会返回新文件的内容，浏览器还会把这个结果当作旧版本永久缓存。

**原因。** 先 `stat` 拿版本号，再单独 `readBytes` 读内容，两步之间没有保证是同一份文件。[media-references.ts#L35](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/media-references.ts#L35) · [#L52](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/media-references.ts#L52)

**为什么危害很小。** 文件一旦被替换，旧版本链接本来就会被 302 重定向到新版本（版本号对不上）。所以无论有没有这个竞争，打开旧链接最终看到的都是新内容。区别只在于「旧版本号」这个缓存条目里装的是新内容。除非有功能依赖「版本号等于内容身份」，否则用户感受不到。

**修复。** 先读出字节，用字节的 SHA-256 作为版本号，只有请求的版本与它相符才返回 200，否则 302 到新版本。[fix-media-content-version.diff](isolation/unit25-revocation/fix-media-content-version.diff) 代价是 HEAD 请求也要读文件。Chrome 1/1，媒体路由测试 24/24。

**复核意见：机制确认，但实际影响很小。建议降级，不必单独上报。**

---

### 8. 插话的日志批次被截断后，已受理的消息丢失

**现象。** 用户将一条已受理的消息从下一轮改为插入当前轮。Host 在同一次写入中先从 `next-turn` 移除它（`outcome: 'canceled'`），再以原消息 ID 插入 `next-step`。若持久化前缀只包含移除，冷启动后两个队列和用户历史都没有这条消息。首次入队记录仍在，因此原 `requestId` 重试返回 `accepted: true`，不会再入队。显式唤醒后，模型也收不到它。[插话与重试](upstream/packages/api/session-controller/src/commands.ts) · [中断恢复](upstream/packages/core/session/src/repair.ts)

| 存储及截断条件 | 冷启动观察 |
| --- | --- |
| 未压缩 JSONL | 移除前（A）保留在原队列；仅移除已落盘（B）时丢失；两条都落盘（C）时保留在下一步队列 |
| 默认 zstd，仅两条插话记录 | 对实测单块帧逐字节扫描，只恢复零条或两条 |
| 默认 zstd，同批次先有两条保留原内容的队列编辑 | 使用 48 KiB、56 KiB 两种文本填充，跨块帧都能恢复 B。移除行已完整、插入行尚未完整时，生产读取器接受该前缀。每个产生 B 的字节位置都由独立 Host 冷启动核对 |
| SQLite，每事件独占一帧 | 第一条插入前或插入后杀进程均保留原队列。事务提交后杀进程，消息在下一步队列 |

本轮逐字节扫描含零字节和完整帧。按“小批次、48 KiB、56 KiB”排列，原版分别检查 291、341、341 个位置，九补丁版分别检查 294、343、344 个。两版产生 B 的位置数均为 0、14、15。两种大批次的明文分别为 148,666 和 173,242 字节，所有 B 都只解出了第一个块的 131,072 字节。这是两组可达样本，不能据此推断全局最小批次或实际故障概率。原版和九补丁版各有 39 组冷加载与 Lean 完全一致，包括全部 29 个 zstd B 位置、3 个完整帧对照及 7 个既有观察。

**触发条件。** 前次九补丁版录制中，两组填充高度可压缩，148,666 和 173,242 字节的明文分别压成了 342 和 343 字节的帧。按从帧首保留的字节数计，只有 324–337 和 324–338 分别产生了 B。Host 用一次 `writeFile` 追加整个帧，随后调用 `fsync`。这种大小的帧通常一次底层 `write` 就能写完。测试记录了 `writeFile` 边界，没有跟踪系统调用次数。完整写入内核后，单独杀掉 Host 不会撤回帧尾。这里“默认配置可触发”指生产解码器会接受这种截断前缀。它模拟的是 `fsync` 完成前断电或操作系统崩溃、使存储层仅持久化部分写入的情形。压缩率较低的真实内容可能形成跨多个存储页的大帧，系统故障时部分页面落盘的机会更多。本次未测量这种故障的发生率。

**与 #2 的区别。** 普通领取没有 `canceled` 标记，九补丁版会在冷启动时把尚未写入用户历史的消息放回原队列。插话移除带有该标记，修复版跳过；原版没有已领取输入恢复逻辑。两版在 B 的结果相同。

**证据。** `./check.sh` 的 `record_steer_recovery` 在零补丁和九补丁 Host 上运行。未压缩 JSONL、SQLite 和普通领取共 14 组；另对两条基线的默认压缩帧扫描全部字节位置，并冷加载所有 B 前缀和完整帧对照。对比 Lean 推导的两个队列、用户历史、重试回执、重新入队与唤醒后的模型请求。[双基线驱动](test-support/check-recorded-cases.py) · [生产解码器扫描](test-support/steer-recovery/zstd-prefix.ts) · [真实 Web Host 回归](test-support/steer-recovery/steer-recovery.e2e.ts)

**模型。** `before_keeps_next_turn`、`removed_loses_prompt_on_retry` 和 `inserted_keeps_next_step` 分别覆盖 A、B、C。`claim_restart_depends_on_baseline` 解释普通领取对照。`repaired_preserves_prompt` 的量化范围限于领取协议，不包含插话的两个持久化事件。[插话定理](model/Model/SteerRecovery.lean) · [领取定理](model/Model/Recovery.lean)

**候选修复。** 一种方案把两个队列的变化编码为单条移动记录。`atomic_move_survives_restart` 证明，记录未写完时消息留在原队列，写完后消息在目标队列。另一种方案给插话移除加上可持久识别的移动标记，冷恢复时按原消息 ID 配对；没有后续插入的移除需要恢复。显式删除也使用 `canceled`，恢复规则必须能区分两者。两种方案均未修改上游实现。

**复核意见。严重度中低，未报告给上游。** 两项都会丢失一条已受理的消息，同 ID 重试也无法挽回。#2 只需进程在领取后、记录用户消息前崩溃，定为中。#8 在上述两个跨块帧中需要更罕见的存储层撕裂写入，且只有很窄的截断范围会留下 B，因此定为中低。

---

### 9. 崩溃后后台任务的登记永远没有结算记录

**现象。** 后台任务开始时写 `job/registered`，结束时写 `job/settled`，两条记录之间是任务的整个运行期（`jobs-local` 的 `recordSessionEvent`）。上游类型注释说结算记录与登记按同一个 jobId 成对出现。如果 Host 在两者之间崩溃，冷恢复只补回合、步骤、工具结果、审批和已领取的消息，不处理任务记录，于是日志里留下一条永远不会结束的登记。重启后任务的实时状态已经随进程消失，日志却仍显示它已登记、未结算。[任务记录](upstream/packages/jobs/jobs-local/src/index.ts) · [任务事件类型](upstream/packages/jobs/jobs/src/types.ts) · [冷恢复](upstream/packages/core/session/src/repair.ts)

**为什么危害很小。** 这两种事件被标为仅用于日志（log-only），生产代码不从它们重建运行状态，所以界面和模型都不会看到一个卡住的任务。受影响的只有审计记录，性质与 #6 相同。

**证据。** 崩溃前缀扫描用两条基线各自的冷恢复打开 system-stop 停止调度中带后台任务那一组日志的每个记录前缀：修复版 11 次、原版 10 次冷启动停在登记之后、结算之前，打开后都没有结算记录。九个修复补丁都不涉及任务记录，所以两版行为相同。[前缀扫描](test-support/crash-prefix-sweep.ts) · [Web Host 用例](test-support/system-stop.e2e.ts) · [事件原子性](docs/EVENT-ATOMICITY.md)

**候选修复。** 冷恢复时为没有结算的登记补一条 `job/settled`，状态记为失败并注明进程中断。任务不属于某个回合，登记可能出现在更早的回合里，所以补记需要扫描整个日志，而不只是最后一个未结束的回合。未修改上游实现。

**复核意见。严重度低，未报告给上游。** 只影响审计记录，没有用户可见的后果；触发只需要任务运行期间进程崩溃。

---

---

### 编号对照与补丁

本文编号与旧版「10 项候选」的顺位不同。下表给出每条对应的旧顺位、单元目录、Lean 文件里发现它的检查，以及修复补丁。

| 本文 | 旧顺位 | 单元目录 | 发现它的 Lean 检查 | 修复补丁 |
| --- | --- | --- | --- | --- |
| #1 同批重复 ID | 第 2 项（31①） | [agents/unit31-same-turn-calls](agents/unit31-same-turn-calls/REPORT.md) | `Unit31.lean`：`replayable`，`judge` 的 `readback` 检查 | [fix-duplicate-tool-batch.diff](agents/unit31-same-turn-calls/fix-duplicate-tool-batch.diff) |
| #2 崩溃丢消息 | 第 1 项（21） | [recovery/unit21-host-crash-recovery](recovery/unit21-host-crash-recovery/REPORT.md) | `Unit21.lean`：`restoreAdmission`，`judge` 的最后一项检查 | [fix-claimed-prompt.diff](recovery/unit21-host-crash-recovery/fix-claimed-prompt.diff) |
| #3 未启动卡缺字段 | 第 8 项（34） | [recovery/unit34-unstarted-step](recovery/unit34-unstarted-step/REPORT.md) | `Unit34.lean`：`webCards`，`judge` 的 "wrong restored cards" 检查 | [fix-unstarted-card-head.diff](recovery/unit34-unstarted-step/fix-unstarted-card-head.diff) |
| #4 卡片合并 | 第 5 项（30，跨轮）、第 4 项（31②，同轮） | [agents/unit30-child-rewake](agents/unit30-child-rewake/REPORT.md)、[agents/unit31-same-turn-calls](agents/unit31-same-turn-calls/REPORT.md) | `Unit30.lean`：`render`；`Unit31.lean`：`chatCards` | [fix-web-tool-card-turn.diff](agents/unit30-child-rewake/fix-web-tool-card-turn.diff)、[fix-web-tool-card-step-standalone.diff](agents/unit31-same-turn-calls/fix-web-tool-card-step-standalone.diff) |
| #5 插件改写身份 | 第 7 项（4） | [gate/unit4-args](gate/unit4-args/REPORT.md) | `Unit4.lean`：`clauses`（smh 穷举 256 组，拒绝 170 组） | [fix-freeze-identity.diff](gate/unit4-args/bugs/fix-freeze-identity.diff) |
| #6 审批缺终态 | 第 6 项（23） | [approval/unit23-approval-host-crash](approval/unit23-approval-host-crash/REPORT.md) | `Unit23.lean`：`closeAudit`，`judge` 的 `missingTerminalReason` | [fix-pending-approvals-standalone.diff](approval/unit23-approval-host-crash/fix-pending-approvals-standalone.diff) |
| #7 旧版本链接 | 第 3 项（25） | [isolation/unit25-revocation](isolation/unit25-revocation/REPORT.md) | `Unit25.lean`：`checkVersion` | [fix-media-content-version.diff](isolation/unit25-revocation/fix-media-content-version.diff) |
| #8 插话截断丢消息 | 后续发现 | [插话冷恢复回归](test-support/steer-recovery/steer-recovery.e2e.ts) | [removed_loses_prompt_on_retry](model/Model/SteerRecovery.lean) | 仅有设计方案 |
| #9 任务登记无结算 | 后续发现 | [崩溃前缀扫描](test-support/crash-prefix-sweep.ts) | 扫描的 `job-unsettled` 配对检查 | 仅有设计方案 |
| 不再列为问题 | 第 9 项（35） | [ui/unit35-paged-card](ui/unit35-paged-card/REPORT.md) | — | 作为 #3 的分页回归用例 |
| 不再列为问题 | 第 10 项（36） | [ui/unit36-paged-unknown](ui/unit36-paged-unknown/REPORT.md) | — | 作为回归用例 |


---

### 不再列为问题

**单元 35 · 分页只补入声明时，未启动卡不刷新。** 在干净原版上，不管怎么分页，未启动卡本来就缺字段（就是 #3）；单打 35 的补丁没有任何变化。只有先打了 #3 的补丁，这个刷新时机问题才看得见，而且触发它的「结果先到、声明后补」分页是测试夹具截出来的。真实 Host 的一页里，声明和结果是一起的。结论：不是原版上的独立缺陷，作为 #3 的分页回归用例保留。

**单元 36 · 分页只补入声明时，结果未知卡缺字段。** 结果未知的调用有真实的 `tool/call` 事件，实测的正常加载（含真实分页）都显示了正确字段。测试把首包里的启动事件换成别的事件、再单独补声明时，观察到字段缺失。单独移植 36 的补丁也不能通过回归。目前只在这个受控对照中复现，保留为回归用例。

---

### 其他发现（不是缺陷，供参考）


**文档自相矛盾，需要维护者决定。**
- **工具作用域是否继承**（Q4）：Glossary 说是两层扁平结构；工具文档和代码是「预设 → agent」的链式继承。按 Glossary 建模有 12,320 个用例与实现不符。[单元 2](gate/unit2-visibility/REPORT.md)
- **预设的 `allow` 能否挡住自己注册的工具被子级继承**（Q5）：文档措辞有歧义，代码按整条链过滤。生产代码目前只在 agent 上设限制，所以暂无实际影响。[单元 2](gate/unit2-visibility/REPORT.md)
- **钩子能改调用的哪些部分**（Q3）：流水线概览说三个 waterfall 都能改写调用，工具文档说名字和参数不能改。这正是 #5 的文档根源。[单元 4](gate/unit4-args/REPORT.md)
- **不可执行的工具是否还要审批**（Q1）：未知工具会先经过策略和审批，最后才返回 `UNKNOWN_TOOL`。用户可能会被问一个最终根本跑不了的调用。[单元 1](gate/unit1-gate/REPORT.md) · [单元 3](gate/unit3-ptc/REPORT.md)

**上游讨论帖复查。**
- [#453](https://github.com/deepseek-ai/deepseek-harness/discussions/453)（并发审批串单）、[#5885](https://github.com/deepseek-ai/deepseek-harness/discussions/5885)（后端待批但界面无卡片）：在 `2e39e70` 上均未复现。[单元 9](approval/unit9-web-approval/REPORT.md) · [单元 15](approval/unit15-approval-recovery/REPORT.md)
- [#10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)（切到 Auto review 后调用被误取消）：当前版本未复现。在原帖对应的旧版 `0.2.1-rc.2` 上找到一条能造成持续误取消的路径：Auto review 卸载时，第一次读权限碰到已失效的上下文而抛错，后续清理被跳过，会话留在 Auto 状态，旧监听器已关闭，之后的调用都在审核前被取消。上游提交 `08e48f34b5` 已改掉这处读取。这条路径是否就是原帖的成因，需要原帖的 Windows 配置和日志才能确定。[单元 10](approval/unit10-auto-review-switch/REPORT.md) · [单元 11](approval/unit11-auto-review-reload/REPORT.md) · [单元 12](gate/unit12-tool-removal/REPORT.md)

单元 32–52 的其他验证（冷恢复、后台任务、PTC 预算与网络、文件投递等）没有发现新缺陷，结果见各单元的 `REPORT.md`。

---

### 复核方法与边界

**模型定理与有限输入比对。** 单元 1 的 Lean 定理对模型中的任意守卫列表成立。任一守卫拒绝，工具体就不会运行；增加守卫只能收紧放行条件；重排同一组守卫不改变工具体是否运行。实现侧另外枚举了 21,000 个输入并比较模型和 TypeScript 的输出。单元 2–5 也枚举了各自定义的有限输入域，其中单元 4 的 256 种插件动作组合直接用于核对执行和审计。单元 6–8 在模型中证明性质，再与指定环境和场景的真实运行比较，分别覆盖 21 个沙箱用例、24 组文件权限回放和 80 组 Seatbelt 网络用例。[守卫定理](gate/unit1-gate/lean/Unit1.lean) · [单元 4](gate/unit4-args/REPORT.md) · [单元 6](isolation/unit6-sandbox-failure/REPORT.md) · [单元 7](isolation/unit7-session-isolation/REPORT.md) · [单元 8](isolation/unit8-network-isolation/REPORT.md)

**系统测试中的 Lean 判定器。** 从单元 9 起，许多单元把可执行的 Lean 规格用作测试预言机（oracle）。测试驱动真实 Host、浏览器或文件系统，采集日志、界面和副作用，再用判定器及测试断言核对这条实际轨迹。例如，单元 31① 在原版上观察到两个工具体均已执行，正式读取器随后拒绝打开该会话；修复后，同一场景在执行前拒绝了重复 ID，日志仍可读。模型定理证明的是所定义规则的性质，运行结果给出实现偏离规格的具体反例，补丁回归说明已测场景恢复了预期行为。九项实现结论的证据来自这些运行记录；本项目没有建立 Lean 模型与完整 TypeScript 实现之间的等价性证明。[单元 9](approval/unit9-web-approval/REPORT.md) · [单元 31](agents/unit31-same-turn-calls/REPORT.md)

这次复核（2026-11-22）在一份干净的 `2e39e70` 检出上逐条阅读相关源码，确认每个现象都有对应的代码原因，并核对了文档原文。#5 重新运行了探针，结果与原记录一致。其余各项的 Chrome / 真实 Host 结果沿用各单元原有的实测记录，这次没有重跑。#3 中「分叉也会触发」的结论只来自读代码。

旧版本的完整记录（包括每次独立基线复核的细节）见分支 `codex/internal-issue-summary-review` 的提交 [a7e3b2f](https://github.com/VeriInfra-Lab/deepseek-harness-proof/blob/a7e3b2f/issue_summary.md)。
