# 问题 10：在领取与写入历史之间停止回合，已受理的消息丢失

[Issue #10](https://github.com/VeriInfra-Lab/deepseek-harness-fork/issues/10) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md) · [事件原子性](../../docs/EVENT-ATOMICITY.md)

**状态。** 严重度中。本地修复版已包含补丁，未报告给上游。[基线补丁](../../evidence/turns/unit17-stop-boundary/fix-cancel-claimed-prompt.diff) · [独立补丁](../../evidence/turns/unit17-stop-boundary/fix-cancel-claimed-prompt-standalone.diff)

**原版复现。** 提交一条消息，在领取 splice 与第一条 `user/message` 之间调用 `session/cancel`。回合写出 `turn/end aborted`，消息从两个队列消失，用户历史和模型请求中也没有它。原 `requestId` 重试返回 `accepted: true`，因为请求已受理而不会重新入队。触发只需要一次用户停止，窗口在实际部署中的时长和命中率未测量。此前只有 #2 冷恢复补丁的基线也会丢失这条输入，因为正常写出的步骤或回合结束会清空冷恢复的领取记录。[回合循环](../../upstream/packages/core/agent-loop/src/agent.ts) · [停止与重试去重](../../upstream/packages/api/session-controller/src/commands.ts)

**修复。** 每次领取保留源队列和原消息，包括消息 ID 和请求元数据。首次接纳用户输入的追加循环是同步的，外部停止请求不能在两条追加之间插入；每条成功的追加都会按 ID 销账。普通 Web 停止在写 `step/end`（若有）与 `turn/end` 之前，按原顺序向每条受影响队列的开头写一条普通插入 splice。日志中的取消原因仍使用原有的 `AgentCancelCause` 格式。显式清空时丢弃领取记录；正常准入、插件拒绝和非中止错误仍沿用各自的处理路径。仅恢复队列不会启动回合。[领取与通知](../../upstream/packages/core/agent-loop/src/inbox.ts) · [取消回归](../../upstream/packages/core/agent-loop/tests/cancel.spec.ts)

**子 agent 中断。** `session/cancel` 会保留已领取但尚未写进历史的输入。`subagents.interrupt` 约定终止当前已领取的任务，只保留尚未领取的后续输入。早期 #10 补丁对两者都执行了恢复。祖先在子 agent 的第一步前中断时，初始任务被放回 `next-turn`。冷成员用例已从创建链恢复并核对了 `reviewer/checker`，最后一次中断把刚领取的 `resume` 放回 `next-step`。两次都是子 agent 已空闲、收件箱仍非空，结算观察器等待下一次队列变化，无法释放本次激活。两例在干净的 `2e39e70` 和仅含前九个补丁时均通过，在早期 #10 上均超时。修订版保留上游子代理接口及两个原测试的断言。普通会话的 Web 停止入口显式调用内置驱动的 `stopPreservingInput()`，旧驱动仍使用其 `cancel`。默认的 `Agent.cancel` 签名、日志格式和领取处理都沿用原约定。[中断接口](../../upstream/packages/subagent/subagent/src/index.ts) · [结算观察器](../../upstream/packages/subagent/subagent/src/manager.ts)

| 保留队列的入口 | 对已领取、未入历史的输入如何处理 | 依据 |
| --- | --- | --- |
| [普通 Web 停止](../../upstream/packages/api/session-controller/src/commands.ts) | 内置驱动放回各自队首 | 用户可用原请求重试，但去重后不会产生第二次入队。五个窗口的录制直接覆盖此入口。 |
| [账号登出](../../upstream/packages/llm/llm-deepseek-account/src/account-tasks.ts) | 终止当前账号任务，保留未领取队列 | 按正在运行的 agent 的最近请求路由筛选。登出后不应因下次唤醒再次提出被终止的任务。此项为源码及原行为核对。 |
| [CUA 环境重置](../../upstream/packages/experimental/cua-mcp/src/server.ts) | 沿用普通取消 | 工具在 `runMaintenance` 中运行；重置中止维护活动、释放环境再等空闲。这条路径本身不领取对话消息。 |
| [宿主暂停目标](../../upstream/packages/goal/goal-round-driver/src/index.ts) | 中止当前目标轮次，保留未领取输入 | 驱动区分已领取和仍排队的预约。恢复目标由目标驱动安排，暂停时不重新投递当前预约。 |
| [子代理中断](../../upstream/packages/subagent/subagent/src/manager.ts) | 已领取任务作废，未领取的后续输入继续停放 | 用户和祖先共用已公开的中断契约。空闲且队列为空时激活才结算。 |
| [初始化失败或销毁](../../upstream/packages/core/agent-loop/src/index.ts) | 初始化失败保留原队列；已就绪实例销毁时清队列 | 保留路径用于创建失败的清理，避免在发布失败时唤醒新轮。它没有用户要求重投当前任务的含义。 |

上游已有 `cancel({ keepInbox: true }) does not restore work already claimed by a waking send`，明确断言已领取输入作废。早期 #10 为了保护 Web 已受理请求反转了这个断言；此次恢复了上游原测试，另给显式 Web 停止增加用例。Lean 的 `abortTurn true` 只用于修复版 Web 调度。普通子代理中断没有送进这组 Lean 录制。[驱动用例](../../upstream/packages/core/agent-loop/tests/cancel.spec.ts)

**与 #2 的交互。** 冷恢复扫描领取之后的每条插入记录，用其中的消息 ID 移除待恢复项。因而即使只写完第一条队列的恢复 splice 就崩溃，恢复器也只补另一条。两条都已写出时，只补缺少的结束记录。如果恢复 splice 写入失败，驱动报告写入错误并留下开放的步骤和回合供冷恢复处理；取消测试注入了这一故障。基线回归覆盖部分恢复、完整恢复及已写步骤结尾的前缀。独立补丁只修复运行中的取消；基线另外包含 #2 的冷恢复实现。[恢复器](../../upstream/packages/core/session/src/repair.ts) · [前缀回归](../../upstream/packages/core/session/tests/repair.spec.ts)

**基线的跨重启回归。** 真实 Web Host 先让 `next-step` 的恢复 splice 落盘，在下一条 `next-turn` 恢复写入前受控地终止进程。第一次冷打开只补缺少的 `next-turn`；第二次没有重复写。回归核对原消息 ID、请求元数据和终态。[进程回归](../../evidence/turns/unit17-stop-boundary/claim-crash.e2e.ts)

**待审的 #2 持久化补丁。** 基线的 `keepInbox: false` 对已领取输入只做内存丢弃。如果随即杀掉 Host，且还没有步骤或回合结尾，冷恢复看到的日志与“刚领取就崩溃”相同，会放回两个 ID。这项未纳入修复版基线。可选补丁增加必需的持久化事件 `agent/inbox/claims-discarded` 和 `Agent.cancel` 的 `void | Promise<void>` 回执，调用端可等待落盘，旧 Host 不能读取包含新事件的日志。测试注入 flush 失败、重试，并在回执成功后立即 SIGKILL；独立运行器比较基线和加补丁后的两次冷打开，并遍历带丢弃决定的前缀和部分修复。现有 Lean 定理覆盖的是 Web 停止，没有证明这套持久化协议。常规前缀扫描的 186 份日志不包含这个显式丢弃调度，故单独报告。[候选补丁](../../evidence/turns/unit17-stop-boundary/fix-durable-claim-discard.diff) · [独立对照](../../evidence/turns/unit17-stop-boundary/optional-discard/check.py)

拆分后，agent-loop、session、agent、ACP、subagent、goal 与 session-controller 共 174 个测试文件在两种配置都通过。基线通过 3,779 个用例，加候选补丁后通过 3,780 个，多出的一例检查丢弃回执失败与重试。独立 Host 对照在同一崩溃点观察到基线放回两条消息，带候选补丁时两次冷打开均为零。

**通知。** `agent/inbox/claimed` 表示某一回合确实领取过输入。API catalogue 只登记该事件的签名。Web 和 session-controller 从 inbox 投影读取队列，普通恢复 splice 会更新投影并发出已有的 `agent/inbox/inserted`。下次实际领取同一消息时再发出带新回合的 claimed。ACP 按消息 ID 关联回合，子代理协调器已监听 inserted；任务、目标和用户提问各自监听领取或回合结算。这里沿用已有通知。专项测试覆盖驱动、Web 队列和持久化状态。对其他插件的结论限于上述源码检查。[事件目录](../../upstream/packages/extensions/tool-cordis/src/api-catalog.ts) · [队列视图](../../upstream/packages/api/session-controller/src/state/controller.ts)

**双基线实测。** 每版在 `tools.resolve`、`systemPrompt.assemble`、`agent/pre-step`、`agent/request`、`llm.prepareCall` 五处各运行 11 种调度，另有 5 种提交准入调度。比较两个队列、用户历史、回合终态、请求回执和重试是否重新入队。[Web Host 测试](../../evidence/shared/await-interleavings.e2e.ts) · [逐项重放](../../evidence/shared/check-recorded-cases.py)

| 调度 | 原版 | 修复版 |
| --- | --- | --- |
| 只停止 | 目标丢失 | 原消息停在 next-turn，等待唤醒 |
| 停止后提交另一条消息 | 只执行后来的消息 | 先执行目标，再执行后来的消息 |
| 全部 25 种窗口内停止 | 目标丢失，重试被去重 | 目标在队列或历史中恰有一份，重试被去重 |
| 其余 35 种 | 与修复版一致 | 与原版一致 |

原版 60/60 对应 `runWindow false` 或提交准入模型，修复版 60/60 对应 `runWindow true` 或同一准入模型。`stop_in_window_loses_target`、`stop_in_window_not_linearizable` 描述原版反例；`restoring_cancel_linearizes`、`restoring_cancel_is_cancel_before_claim` 证明修复模型中列出的窗口组合可线性化，含停止时等价于领取前停止。额外的驱动级用例在上述五处逐一切换 `keepInbox`，同时核对两条队列和步骤关闭顺序。扫描要求原版出现该反例、修复版为 0。本次原版观察到 200 次 `cancel-claim`。[Lean 定理](../../lean/model/Model/Proofs/AwaitWindow.lean) · [扫描](../../evidence/shared/crash-prefix-sweep.ts)
