# 问题 3：冷加载时，「未启动」工具卡没有工具名和参数

[Issue #3](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/3) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**通俗地说。** 待办清单上写着「打电话给张三」，还没打就被打断了。事后翻记录，只剩一条「未完成」，看不出是给谁打电话、要说什么。其实这些信息就写在当初的计划里，界面只是没去读。

**现象。** 模型声明了一个工具调用，但工具还没开始执行时，Host 崩溃。恢复时 Harness 给它补一条 `TOOL_NOT_STARTED` 结果。之后打开或刷新页面，这张卡的工具名为空，也看不到参数。

**原因。** 工具卡的标题信息（名字、参数）只从 `tool/call` 事件读取，不读 `assistant/message` 里的声明。未启动的调用没有 `tool/call`，所以只剩下结果，名字是 `''`，参数为空。[tool.ts#L100-L110](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/src/client/conversation-nodes/tool.ts#L100-L110) · [tool.ts#L282](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/src/client/conversation-nodes/tool.ts#L282)

**范围比原记录更大。** 原记录只说「同轮两步」的场景。按代码，任何冷加载的 `TOOL_NOT_STARTED` 卡都会缺字段。会话分叉（fork）时，如果切点处有已声明、未启动的调用，也会补同样的结果（[fork.ts#L29](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/fork.ts#L29)），所以分叉出的会话也会出现这种卡。分叉这条路径是按代码推出的，没有实测。

**修复。** 对没有 `tool/call` 的 `TOOL_NOT_STARTED` 结果，从同一步的助手消息里按调用 ID 找到声明，读出工具名和参数。[fix-unstarted-card-head.diff](../../evidence/recovery/unit34-unstarted-step/fix-unstarted-card-head.diff)（只需其中 `tool.ts` 部分）

**实测。** 用两个不同 ID 的两步场景，在干净的原版上能单独复现缺字段；只打这个补丁后，第二张卡显示 `unit32_probe / ARG_FRESH` 和「未启动」，刷新后一致。若两步复用同一 ID，还会叠加 #4 的合卡问题，单打此补丁不够。

**复核意见：确认。**

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 34 [`f3_original_fails`](../../lean/properties/recovery/unit34-unstarted-step/Unit34/Spec.lean#L58)、[`f3_fork_original_fails`](../../lean/properties/recovery/unit34-unstarted-step/Unit34/Spec.lean#L100)；单元 35 [`c1_original_fails`](../../lean/properties/ui/unit35-paged-card/Unit35/Spec.lean#L128)；单元 36 [`n3_original_fails`](../../lean/properties/ui/unit36-paged-unknown/Unit36/Spec.lean#L81)。
