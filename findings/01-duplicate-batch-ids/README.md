# 问题 1：同一批工具调用里 ID 重复，会话日志读不回来

[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/1) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**通俗地说。** 服务员一次接了两道菜，两张单子都写成了「3 号桌」。厨房照做了两道菜，账本也记了两笔。第二天会计翻账本，看到同一个编号出现两次，认定账本被篡改，整本拒绝打开。Harness 写日志时不查编号重复，读日志时却把重复当成损坏，结果写出了一份连它自己都读不回来的日志。

**现象。** 模型一次返回两个工具调用，二者的调用 ID 相同。Harness 照常执行两个工具，也把两条结果写进日志。之后读取这个会话时，读取器抛出 `SessionPersistenceCorruptionError`，会话无法打开。

**原因。** 写入端和读取端的规则不一致。
- 写入端：AgentLoop 拿到模型的调用列表后直接执行，没有检查 ID 是否重复。[agent.ts#L592](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L592)
- 读取端：v4 格式校验规定，一条助手消息里不能出现两个相同的调用 ID，遇到就报错 `assistant/message repeats advertised tool call`。[relationships.ts#L160](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-format-v3-to-v4/src/relationships.ts#L160)

也就是说，Harness 自己会写出自己认为损坏的日志。不同步骤之间复用已结算的 ID 是允许的，读取端会放行。

**触发条件。** 模型（或模型服务）在同一批里返回重复 ID。这取决于供应商，但 Harness 不应假设模型输出一定合法。

**修复。** 在执行之前检查整批 ID。有重复就不执行任何工具，把这次输出记为失败尝试，以 `INVALID_RESPONSE` 结束本轮。[fix-duplicate-tool-batch.diff](../../evidence/agents/unit31-same-turn-calls/fix-duplicate-tool-batch.diff)

**实测。** 修复前：`A,A` 正序、反序完成，两个工具都执行，会话读不回。修复后：`A,A`、`A,B,A`、`B,A,A` 都在执行前被拒绝，日志可读；两个合法对照正常。Chrome 5/5。

```sh
DSH_UNIT31_BASELINE=1 ./evidence/agents/unit31-same-turn-calls/run.sh --reporter verbose   # 修复前，通过即表示复现
./evidence/agents/unit31-same-turn-calls/run.sh --reporter verbose                         # 修复后
```

**复核意见：确认。** 写入端无检查、读取端拒绝，两处代码都已核对。

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 31 [`i1_original_fails`](../../lean/properties/agents/unit31-same-turn-calls/Unit31/Spec.lean#L29)、[`i2_original_fails`](../../lean/properties/agents/unit31-same-turn-calls/Unit31/Spec.lean#L42)；单元 32 [`k1_original_fails`](../../lean/properties/recovery/unit32-call-restart/Unit32/Spec.lean#L27)、[`k4_original_fails`](../../lean/properties/recovery/unit32-call-restart/Unit32/Spec.lean#L46)。
