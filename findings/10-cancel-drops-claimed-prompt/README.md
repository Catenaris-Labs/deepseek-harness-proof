# 问题 10：在领取与写入历史之间停止回合，已受理的消息丢失

[Issue #10](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/10) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md) · [事件原子性](../../docs/EVENT-ATOMICITY.md)

**状态。** 严重度中。本地修复版已包含补丁，未报告给上游。[基线补丁](../../evidence/turns/unit17-stop-boundary/fix-cancel-claimed-prompt.diff) · [独立补丁](../../evidence/turns/unit17-stop-boundary/fix-cancel-claimed-prompt-standalone.diff)

**原版复现。** 提交一条消息，在领取 splice 与第一条 `user/message` 之间调用 `session/cancel`。回合写出 `turn/end aborted`，消息从两个队列消失，用户历史和模型请求中也没有它。原 `requestId` 重试返回 `accepted: true`，因为请求已受理而不会重新入队。触发只需要一次用户停止，窗口在实际部署中的时长和命中率未测量。此前只有 #2 冷恢复补丁的基线也会丢失这条输入，因为正常写出的步骤或回合结束会清空冷恢复的领取记录。[回合循环](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/src/agent.ts) · [停止与重试去重](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/api/session-controller/src/commands.ts)

**修复。** 每次领取保留源队列和原消息，包括消息 ID 和请求元数据。首次接纳用户输入的追加循环是同步的，外部停止请求不能在两条追加之间插入；每条成功的追加都会按 ID 销账。普通 Web 停止在写 `step/end`（若有）与 `turn/end` 之前，按原顺序向每条受影响队列的开头写一条普通插入 splice。日志中的取消原因仍使用原有的 `AgentCancelCause` 格式。显式清空时丢弃领取记录；正常准入、插件拒绝和非中止错误仍沿用各自的处理路径。仅恢复队列不会启动回合。[领取与通知](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/src/inbox.ts) · [取消回归](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/tests/cancel.spec.ts)

**子 agent 中断。** `session/cancel` 会保留已领取但尚未写进历史的输入。`subagents.interrupt` 约定终止当前已领取的任务，只保留尚未领取的后续输入。早期 #10 补丁对两者都执行了恢复。祖先在子 agent 的第一步前中断时，初始任务被放回 `next-turn`。冷成员用例已从创建链恢复并核对了 `reviewer/checker`，最后一次中断把刚领取的 `resume` 放回 `next-step`。两次都是子 agent 已空闲、收件箱仍非空，结算观察器等待下一次队列变化，无法释放本次激活。两例在干净的 `2e39e70` 和仅含前九个补丁时均通过，在早期 #10 上均超时。修订版保留上游子代理接口及两个原测试的断言。普通会话的 Web 停止入口显式调用内置驱动的 `stopPreservingInput()`，旧驱动仍使用其 `cancel`。默认的 `Agent.cancel` 签名、日志格式和领取处理都沿用原约定。[中断接口](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/subagent/subagent/src/index.ts) · [结算观察器](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/subagent/subagent/src/manager.ts)

| 保留队列的入口 | 对已领取、未入历史的输入如何处理 | 依据 |
| --- | --- | --- |
| [普通 Web 停止](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/api/session-controller/src/commands.ts) | 内置驱动放回各自队首 | 用户可用原请求重试，但去重后不会产生第二次入队。五个窗口的录制直接覆盖此入口。 |
| [账号登出](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/llm/llm-deepseek-account/src/account-tasks.ts) | 终止当前账号任务，保留未领取队列 | 按正在运行的 agent 的最近请求路由筛选。登出后不应因下次唤醒再次提出被终止的任务。此项为源码及原行为核对。 |
| [CUA 环境重置](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/experimental/cua-mcp/src/server.ts) | 沿用普通取消 | 工具在 `runMaintenance` 中运行；重置中止维护活动、释放环境再等空闲。这条路径本身不领取对话消息。 |
| [宿主暂停目标](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/goal/goal-round-driver/src/index.ts) | 中止当前目标轮次，保留未领取输入 | 驱动区分已领取和仍排队的预约。恢复目标由目标驱动安排，暂停时不重新投递当前预约。 |
| [子代理中断](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/subagent/subagent/src/manager.ts) | 已领取任务作废，未领取的后续输入继续停放 | 用户和祖先共用已公开的中断契约。空闲且队列为空时激活才结算。 |
| [初始化失败或销毁](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/src/index.ts) | 初始化失败保留原队列；已就绪实例销毁时清队列 | 保留路径用于创建失败的清理，避免在发布失败时唤醒新轮。它没有用户要求重投当前任务的含义。 |

上游已有 `cancel({ keepInbox: true }) does not restore work already claimed by a waking send`，明确断言已领取输入作废。早期 #10 为了保护 Web 已受理请求反转了这个断言；此次恢复了上游原测试，另给显式 Web 停止增加用例。Lean 的 `abortTurn true` 只用于修复版 Web 调度。普通子代理中断没有送进这组 Lean 录制。[驱动用例](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/tests/cancel.spec.ts)

**与 #2 的交互。** 冷恢复扫描领取之后的每条插入记录，用其中的消息 ID 移除待恢复项。因而即使只写完第一条队列的恢复 splice 就崩溃，恢复器也只补另一条。两条都已写出时，只补缺少的结束记录。如果恢复 splice 写入失败，驱动报告写入错误并留下开放的步骤和回合供冷恢复处理；取消测试注入了这一故障。基线回归覆盖部分恢复、完整恢复及已写步骤结尾的前缀。独立补丁只修复运行中的取消；基线另外包含 #2 的冷恢复实现。[恢复器](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/session/src/repair.ts) · [前缀回归](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/session/tests/repair.spec.ts)

**基线的跨重启回归。** 真实 Web Host 先让 `next-step` 的恢复 splice 落盘，在下一条 `next-turn` 恢复写入前受控地终止进程。第一次冷打开只补缺少的 `next-turn`；第二次没有重复写。回归核对原消息 ID、请求元数据和终态。[进程回归](../../evidence/turns/unit17-stop-boundary/claim-crash.e2e.ts)

**显式丢弃与冷恢复（Issue 2）。** 不保留输入的取消收集尚未录入的消息 ID，写一条必需事件 `agent/inbox/claims-discarded`，再等待存储检查点。`Agent.cancel` 返回 `void | Promise<void>`；等待成功的调用方才能确认丢弃。写入失败可以重试，flush 失败时已有的内存记录复用。检查点之后、回合关闭之前杀掉进程，恢复扫描会从未录入的领取中移除这些 ID。对照版本由当前修复版反向应用 [without-discard.diff](../../evidence/turns/unit17-stop-boundary/optional-discard/without-discard.diff) 构建，只去掉丢弃记录的写入与恢复处理，其余修复不变；它在同一位置会放回两条，同时充当不认识新事件的旧 v4 读取器。[Issue 2 完整补丁](../../evidence/turns/unit17-stop-boundary/fix-durable-claim-discard.diff) · [冷启动对照](../../evidence/turns/unit17-stop-boundary/optional-discard/check.py) · [模型与证明](../../lean/model/Model/Proofs/RecoveryFrame.lean)

**取消回执的边界。** 显式承诺丢弃已落盘的调用方须等待 `agent.cancel()` 返回的回执，失败可以重试。目前没有产品调用方等待这个回执：AgentLoop 销毁、子代理停止、归档、goal 卸载和 ACP 发起取消后都继续各自的收尾。因此回执落盘之前进程崩溃，被丢弃的消息仍可能被放回；窗口缩短为一次日志 flush，销毁和归档最终关闭存储时也会落盘。回执由驱动自己观察，失败时记一次警告；生命周期调用方只发出取消，不再处理回执。ACP 的 `session/cancel` 是单向通知，异步存储拒绝记在 Host，客户端正在等待的 prompt 仍依停机结果返回 `cancelled`。同步的取消异常和最终关闭存储句柄的错误仍走各自原有路径。

回归让丢弃 flush 保持未决，验证实例销毁与子代理停止可以完成。祖先中断的另一条用例让所有后续 flush 都保持未决，先观察到子回合以 parent 原因结束，释放存储后才检查激活清理完成。后一项清理本身要等最终持久化。销毁、归档和 ACP 另有存储拒绝用例。Lean 的 `discarded_claim_after_restart` 保证被丢弃的原记录经过任意中间历史仍保留原身份。`discard_restart_does_not_enqueue` 在期间没有重新领取同一 ID 的前提下，比较最终重启前后该 ID 的完整队列条目列表，含来源队列、顺序和重复数。[恢复证明](../../lean/model/Model/Proofs/RecoveryFrame.lean)

**v4 兼容性。** 带未知必需事件的日志由旧 v4 读取器拒绝；无此事件的历史仍可按旧格式打开。给空 splice 加可选字段或把决定标成 `ignorable` 虽能让旧 Host 打开日志，旧恢复器却会忽略丢弃并重新投递。用既有 splice 把领取临时插回再取消，可让归档 Host 理解完整的两条记录，但第一条单独落盘或被实时观察时会暴露已丢弃输入，且会引入两次伪队列变更。延后回执直到自然写出 `turn/end` 也能沿用旧格式，但阻塞中的插件可能在等待该回执才释放步骤。归档 v4 读取器实际拒绝了修复版写出的必需记录；将同一记录的 envelope 改为可忽略后，读取成功，两个 ID 都被放回。因此保留独立的必需事件，沿用 v4 已有的必需事件判别机制。旧 Host 回读含此记录的新日志需要升级。[读取规则](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/session/session-persistence/src/storage-contract.ts)

**通知。** `agent/inbox/claimed` 表示某一回合确实领取过输入。API catalogue 只登记该事件的签名。Web 和 session-controller 从 inbox 投影读取队列，普通恢复 splice 会更新投影并发出已有的 `agent/inbox/inserted`。下次实际领取同一消息时再发出带新回合的 claimed。ACP 按消息 ID 关联回合，子代理协调器已监听 inserted；任务、目标和用户提问各自监听领取或回合结算。这里沿用已有通知。专项测试覆盖驱动、Web 队列和持久化状态。对其他插件的结论限于上述源码检查。[事件目录](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/extensions/tool-cordis/src/api-catalog.ts) · [队列视图](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/api/session-controller/src/state/controller.ts)

**双基线实测。** 每版在 `tools.resolve`、`systemPrompt.assemble`、`agent/pre-step`、`agent/request`、`llm.prepareCall` 五处各运行 11 种调度，另有 5 种提交准入调度。比较两个队列、用户历史、回合终态、请求回执和重试是否重新入队。[Web Host 测试](../../evidence/shared/await-interleavings.e2e.ts) · [逐项重放](../../evidence/shared/check-recorded-cases.py)

| 调度 | 原版 | 修复版 |
| --- | --- | --- |
| 只停止 | 目标丢失 | 原消息停在 next-turn，等待唤醒 |
| 停止后提交另一条消息 | 只执行后来的消息 | 先执行目标，再执行后来的消息 |
| 全部 25 种窗口内停止 | 目标丢失，重试被去重 | 目标在队列或历史中恰有一份，重试被去重 |
| 其余 35 种 | 与修复版一致 | 与原版一致 |

原版 60/60 对应 `runWindow false` 或提交准入模型，修复版 60/60 对应 `runWindow true` 或同一准入模型。`stop_in_window_loses_target`、`stop_in_window_not_linearizable` 描述原版反例；`restoring_cancel_linearizes`、`restoring_cancel_is_cancel_before_claim` 证明修复模型中列出的窗口组合可线性化，含停止时等价于领取前停止。额外的驱动级用例在上述五处逐一切换 `keepInbox`，同时核对两条队列和步骤关闭顺序。扫描要求原版出现该反例、修复版为 0。本次原版观察到 200 次 `cancel-claim`。[Lean 定理](../../lean/model/Model/Proofs/AwaitWindow.lean) · [扫描](../../evidence/shared/crash-prefix-sweep.ts)

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 17 [`window_original_fails`](../../lean/properties/turns/unit17-stop-boundary/Unit17/Spec.lean#L54)。
