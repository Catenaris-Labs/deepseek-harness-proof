# 问题 2：Host 崩溃弄丢已取走、未写入历史的用户消息

[Issue #2](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/2) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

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

**修复。** 崩溃恢复在关闭中断的轮次之前，把「已取走但没有写成 `user/message`」的消息按原 ID 放回队列。已写入或已被显式取消的消息不动。如果恢复只写了一半，下次恢复能识别，不会重复插入。[fix-claimed-prompt.diff](../../evidence/recovery/unit21-host-crash-recovery/fix-claimed-prompt.diff)

**实测。** 用屏障让 Host 停在「已取走、未写入」处，刷盘后 `SIGKILL`，再用同一目录启动。修复后原消息恰好执行一次，只有一条 `user/message`；真实 Host 5/5。

```sh
(cd upstream && pnpm run build:artifacts)
DSH_UNIT21_EXPECT_CLAIM_LOSS=1 ./evidence/recovery/unit21-host-crash-recovery/run.sh -t 'recover a claimed prompt'   # 修复前
./evidence/recovery/unit21-host-crash-recovery/run.sh --reporter verbose                                             # 修复后
```

**复核意见：确认。** 窗口真实存在，长度取决于异步准备阶段是否超过 200 ms 的批量间隔；需要进程崩溃（正常退出会先刷盘）。

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 21 [`r2_original_fails`](../../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Spec.lean#L32)、[`targets_original_fails`](../../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Spec.lean#L84)。
