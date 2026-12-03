# 单元 14 · Web 队列领取和插话

目标为上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是活跃的普通 Web 会话。用户在 QueueDock 对一条原先排在 `next-turn` 的纯文本消息执行编辑、移除或插话，Agent 同时推进到可能领取该消息的边界。消息身份由 `itemId` 决定。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

- **Q1 领取用尽待领身份。** 领取后立即从待领队列撤下该身份。之后抵达的有效编辑、移除和插话请求应返回 `session/queue-item-not-found`。即使领取后暂时还没有持久化 `user/message`，旧请求也不能变更已领版本或再次入队。[Host 队列操作](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L449) · [领取与派发](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L289)
- **Q2 编辑保留身份与位置。** 领取前成功编辑会原位替换待领内容。此消息到达可领取边界且执行顺利时，模型只接纳编辑后的版本一次。[原位替换](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/inbox.ts#L139)
- **Q3 移除使待领消息失效。** 领取前成功移除会使该条消息从队列消失。此后的边界均不能领取该消息，其他消息仍按原有顺序处理。[移除实现](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L505)
- **Q4 插话只改变递送边界。** 当前轮正在运行且消息仍在 `next-turn` 时，成功插话将同一条消息移入 `next-step`。在当前轮进入下一步的条件下，它在当前轮被领一次，后续轮次不会再领。[插话实现](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L494) · [两个领取队列](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/inbox.ts#L108)
- **Q5 后续队列保持 FIFO。** 普通步骤边界只领 `next-step`。轮次边界也可领取 `next-turn` 的第一条。当前测试中，两条排在目标之后的普通消息各在自己的轮次处理一次，顺序不变。[领取实现](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/inbox.ts#L108)

[Lean 模型](../../lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean)对单一消息的合法状态迁移和任意动作序列证明领取计数上界，并检查成功编辑和插话后到达相应边界时的内容和计数。多个消息的排队顺序及领取到实际执行的对应关系由真实 Web 用例和 Lean 判定器核对。

## 问题

- **Q14a**　消息已经插话进 `next-step` 后再次插话，应返回什么？文档只规定 `next-turn` 中的消息插话后移入 `next-step`；设计笔记把 `steer-unavailable` 写作当前轮不再接受插话时的错误。实现对这种情况返回 `session/steer-unavailable` 且不改变队列。独立 judge 只要求队列不变，不限定回执。
