# 问题 4：调用 ID 被复用时，两张工具卡合成一张

[Issue #4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**通俗地说。** 快递柜按取件码存包裹。昨天一个包裹用了取件码 1234，今天另一个包裹又分到 1234。柜子系统只认取件码，于是把今天的包裹放进了昨天的格子，昨天那个包裹的记录被覆盖了。日志里两次调用记得清清楚楚，只是界面只按编号找卡片。

**现象。** 两种场景，根因相同：
- **跨轮复用**（单元 30）：子 agent 第一轮的调用被取消，第二轮用同一个 ID 调用并成功。页面只显示一张卡，位置在第一轮，内容却是第二轮的结果。
- **同轮分步复用**（单元 31②）：同一轮里，第一步调用 A 成功，第二步用同一个 ID 调用 B 失败。页面只剩 B 的失败卡，A 的成功卡不见了。

会话日志本身是对的，两条结果都在。只是界面显示错了。

**原因。** Web 界面按「会话 + 调用 ID」找工具卡；遇到相同 ID，就把后来的事件并进已有的卡。[tool.ts#L304](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/src/client/conversation-nodes/tool.ts#L304) · [assembler.ts#L661](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/src/client/conversation/assembler.ts#L661) 而日志格式允许在上一个调用结算后复用 ID（[relationships.ts#L178](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-format-v3-to-v4/src/relationships.ts#L178)），所以这是合法输入。

**触发条件。** 模型复用调用 ID。有些供应商的 ID 是按批内序号生成的（如 `call_0`），容易复用。

**修复。** 工具卡按「轮号 + 步骤号 + 调用 ID」配对。
- 跨轮：[fix-web-tool-card-turn.diff](../../evidence/agents/unit30-child-rewake/fix-web-tool-card-turn.diff)，可直接应用于原版，Chrome 5/5。
- 同轮分步：[fix-web-tool-card-step-standalone.diff](../../evidence/agents/unit31-same-turn-calls/fix-web-tool-card-step-standalone.diff)，可直接应用于原版，已包含跨轮所需的公共部分，Chrome 2/2。

```sh
DSH_UNIT30_EXPECT_CARD_MERGE=1 ./evidence/agents/unit30-child-rewake/run.sh --reporter verbose   # 跨轮，修复前
./evidence/agents/unit30-child-rewake/run.sh --reporter verbose                                  # 跨轮，修复后
```

**复核意见：确认。** 两个场景是一个根因，建议合成一个 issue，各附最小复现。

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 30 [`w4_original_fails`](../../lean/properties/agents/unit30-child-rewake/Unit30/Spec.lean#L54)；单元 31 [`i3_original_fails`](../../lean/properties/agents/unit31-same-turn-calls/Unit31/Spec.lean#L64)；单元 32 [`k3_original_fails`](../../lean/properties/recovery/unit32-call-restart/Unit32/Spec.lean#L80)；单元 33 [`u4_original_fails`](../../lean/properties/recovery/unit33-interrupted-step/Unit33/Spec.lean#L53)；单元 35 [`c2_original_fails`](../../lean/properties/ui/unit35-paged-card/Unit35/Spec.lean#L143)；单元 36 [`n4_original_fails`](../../lean/properties/ui/unit36-paged-unknown/Unit36/Spec.lean#L104)。
