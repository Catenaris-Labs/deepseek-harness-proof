# 单元 49 · 固定版本的工具契约选择

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。本单元把单元 1、2、37 采用的读法合成一份工具调用契约，并在生产工具管线上核对。上游文档在这些点上仍有歧义，见单元 1 的 Q1 和单元 2 的 Q4、Q5。[历史报告](../../docs/history/gate/unit49-tool-contract.md)

- **K1 受限工具不出现。** 作用域限制排除的工具不在该作用域的工具清单中，也就不会被调用。[作用域限制](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package) · [单元 2 规则](unit2-visibility.md)
- **K2 管线顺序固定。** 可见工具的一次调用依次经过前置策略、审批、守卫、执行包装器和工具体。审批被拒绝或守卫拒绝时，后续阶段不再执行；包装器直接返回时工具体不运行。[单元 1 规则](unit1-gate.md)
- **K3 调用身份贯穿管线。** 调用方提供的父调用标识和根调用标识原样到达前置策略和工具体；身份相同才算同一次调用。[调用身份](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package) · [单元 37](../../docs/history/gate/unit37-hook-identity.md)
- **K4 步骤工具集按名字固定定义。** 一个步骤解析出的工具集为每个名字固定一个定义；分派时按名字取该定义，名字不在集合中时没有可选定义。[步骤工具集](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L210-L221)、[按名字取可执行定义](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L686-L693)

三个组件比较分别覆盖 K1–K2、K3 和 K4。
