# 单元 35 · 未启动工具卡的分页恢复

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。范围是 Web 分页加载同一轮两步复用调用 ID 的工具卡，第二步经冷恢复以 `TOOL_NOT_STARTED` 或 `TOOL_OUTCOME_UNKNOWN` 结算。[历史报告](../../docs/history/ui/unit35-paged-card.md) · [问题 #3](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/3)

- **C1 每个结果一张卡。** 已加载的每个工具结果显示为一张卡，归属它自己的轮次、步骤和调用 ID，按日志顺序排列，状态和输出来自该结果。[会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly)
- **C2 卡头来自同一次调用。** 卡的名称和参数来自这次调用的启动记录。冷恢复写下的结果在启动记录尚未加载时，取本步骤的声明；从未启动的调用取声明。名称和参数不得借用同一调用 ID 在别的步骤里的记录。[工具卡组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/README.md) · [冷恢复的结果](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/README.md#failure-and-cancellation)
- **C3 补入更早的页面后刷新已显示的卡。** 补入的历史提供了卡头证据时，已显示的卡随之更新，不保留旧的空卡头或错误卡头。[会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly)

组件比较把每种分页切法交给生产组装器和 Chat 视图，覆盖 C1–C3。原版违反 C3（问题 #3），修复版全部满足。真实 Chrome 分页由浏览器用例检查。
