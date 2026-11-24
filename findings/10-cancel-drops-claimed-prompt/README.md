# 问题 10：在领取与写入历史之间停止回合，已受理的消息丢失

[验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md) · [事件原子性](../../docs/EVENT-ATOMICITY.md)

**现象。** 一条已受理的消息开始一个回合时，Host 先从队列领取它（`agent/inbox/spliced`，不带 `outcome`），之后才写入 `user/message`。两者之间要依次等待工具解析、系统提示词组装、`agent/pre-step`、`agent/request` 和模型调用准备，每一步之后都检查中止信号。用户在这段时间内停止回合时，`session/cancel` 按约定保留待处理队列，但已领取的消息只存在于 `preStep` 的局部变量中。回合以 `turn/end aborted` 结束，这条消息既不在队列中，也不在用户历史中，模型从未收到它。原 `requestId` 重试返回 `accepted: true`，不会重新入队。[领取与写入](../../upstream/packages/core/agent-loop/src/agent.ts) · [取消接口](../../upstream/packages/api/session-controller/src/index.ts) · [重试去重](../../upstream/packages/api/session-controller/src/commands.ts)

**为什么冷恢复也救不回来。** 修复版的冷恢复（#2 的补丁）只恢复“未完成步骤”中已领取的输入，遇到 `turn/end` 就清空记录。这里的回合已经正常写出了 aborted 结尾，重启后不会恢复。原版没有这项恢复。两版的这条代码路径相同。

**触发条件。** 不需要崩溃，也不需要日志截断。只要停止请求在一个回合领取输入之后、写入 `user/message` 之前到达。常见情形包括：发送消息后立刻停止；上一回合刚结束、排队消息被下一回合领取时按下停止。窗口长度取决于工具解析和提示词组装的耗时，本项目没有测量它在真实部署中的分布。

**证据。** [`await-interleavings.e2e.ts`](../../evidence/shared/await-interleavings.e2e.ts) 在真实 Web Host 组合中运行，原版和修复版各一遍。它在领取窗口内的五个真实 `await` 点（`tools.resolve`、`systemPrompt.assemble`、`agent/pre-step`、`agent/request`、`llm.prepareCall`）各暂停一次，期间完成 11 种请求组合，再放行。另在提交准入的 `admitPromptContent` 处暂停，测 5 种组合。共 60 种调度，两版观察完全相同，逐项与 Lean 重放一致。含停止的 25 种窗口调度全部丢失目标消息，重试均不重新入队；其余 35 种都等于某个原子顺序。这些日志也进入崩溃前缀扫描，aborted 回合之后的每个前缀都被归为 `cancel-claim`。[双基线驱动](../../evidence/shared/check-recorded-cases.py) · [前缀扫描](../../evidence/shared/crash-prefix-sweep.ts)

| 窗口内完成的请求 | 真实结果 | 与原子顺序比较 |
| --- | --- | --- |
| 新提交、插话提交、同 ID 重试、队列改插话 | 目标先被记录，其余按顺序处理 | 等于“目标写入历史之后再处理” |
| 把已领取的目标改为插话 | `session/queue-item-not-found` | 同上 |
| 停止（单独或与上述组合，25 种） | 目标丢失，其他排队消息保留 | 不等于任何原子顺序 |

**模型。** [`AwaitWindow.lean`](../../lean/model/Model/AwaitWindow.lean) 用共享会话模型的 `submit`、`claim`、`steer`、`recordUser` 迁移重放这些调度，并把同一组请求放到领取之前（`before`）或写入之后（`after`）作为两个原子顺序。

- `window_without_stop_linearizes`：不含停止的调度都等于 `after`。
- `stop_in_window_loses_target`：停止后目标不在任何队列或历史中，重试不重新入队。
- `stop_in_window_not_linearizable`：在全部 11 种窗口组合上，调度不可线性化当且仅当其中含停止。

**候选修复。** 中止回合时，把已领取但尚未写入 `user/message` 的输入放回原队列开头，与冷恢复的规则一致。`restoring_cancel_linearizes` 证明修复后全部 11 种组合都可线性化；`restoring_cancel_is_cancel_before_claim` 证明含停止的调度等于“停止发生在领取之前”。未修改上游实现。

**复核意见。严重度中，未报告给上游。** 后果与 #2、#8 相同：丢失一条已受理的消息，同 ID 重试无法挽回。触发不需要崩溃或存储故障，只需用户在一个短窗口内停止回合，比 #8 容易；但窗口长度未测量，因此没有定得比 #2 更高。
