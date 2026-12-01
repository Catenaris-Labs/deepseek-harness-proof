# 单元 37 · Hook 看到的调用身份

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是注册在工具管线各阶段的 Hook 对同一次调用的观察。[历史报告](../../docs/history/gate/unit37-hook-identity.md)

- **H1 Hook 看到同一次调用。** 前置策略、守卫、执行包装器、工具体、后置处理和结果事件看到相同的会话与调用 ID，以及同一个 agent、工具集和执行令牌。[工具调用管线](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **H2 策略拒绝跳过执行阶段。** 前置策略拒绝的调用不经过守卫、执行包装器和工具体，后置处理和结果事件仍然运行。[工具调用管线](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **H3 Hook 不改变身份。** 包装器可以替换取消信号，后置逻辑可以调整结果，但都不改变调用身份。[单元 49 规则 K3](unit49-tool-contract.md)

组件比较驱动生产工具管线，覆盖 H1、H2；H3 的信号替换由真实 Web 审批用例观察，与模型预测比较，并由独立 judge 判定 H1–H3。
