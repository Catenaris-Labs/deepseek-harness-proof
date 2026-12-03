# 单元 36 · 已执行工具的未知结果如何分页恢复

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。崩溃时点与单元 33 相同：同一轮两步复用 `u33-reused`，第二步工具体已返回、结果尚未落盘，冷恢复补出 `TOOL_OUTCOME_UNKNOWN`。不同在于 Chrome 分页加载恢复后的历史：一次补齐；先补第二步的声明和启动；或只补第二步的声明（启动记录由一条同序号的 `request/header` 占位）。[历史报告](../../docs/history/ui/unit36-paged-unknown.md) · [问题 #3](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/3)

- **N1 恢复与单元 33 相同。** 冷读保留第一步结果，为第二步追加 `TOOL_OUTCOME_UNKNOWN` 并以 `interrupted` 结束该轮；冷读、打开、接管和再次重启都不重跑工具。[单元 33](../recovery/unit33-interrupted-step.md)
- **N2 只有结果时卡头为空。** 首屏只有第二步的未知结果时，卡片显示错误和结果未知，不借用别的步骤的工具名或参数。[单元 35 C2](unit35-paged-card.md)
- **N3 声明足以补出卡头。** 第二步的声明加载后，即使窗口里还没有启动记录，卡片也显示该步自己的工具名和参数，仍为结果未知；第一步的页尚未加载时不显示第一步。[单元 35 C2 C3](unit35-paged-card.md) · [工具卡组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/README.md)
- **N4 补齐后每步一张卡。** 历史补齐后、整页刷新后以及恢复原始分页后，两步各一张卡：第一步为成功和原结果，第二步为错误、本步的名称和参数、结果未知。[单元 35 C1](unit35-paged-card.md) · [会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly)

组件比较驱动三个真实 Host 进程、Chrome 和受控分页，在每个分页阶段读取可见卡片。原版在三种分页方式下都把两步合成一张卡，违反 N4（问题 [#4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4)）；只补声明时还显示空卡头，违反 N3（问题 #3）。
