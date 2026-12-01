# 单元 26 · 工具调用各阶段的身份

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是一次原生工具调用从前置策略到结果的各个扩展阶段。[历史报告](../../docs/history/gate/unit26-call-identity.md)

- **I1 身份贯穿各阶段。** 前置策略、守卫、执行包装器、工具体和结果事件看到同一次调用：相同的调用 ID、根调用 ID、agent、会话、步骤工具集、执行令牌和工具名；没有父调用时根调用 ID 就是调用 ID。[工具调用管线](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **I2 拒绝时没有工具体。** 守卫拒绝的调用不进入执行包装器和工具体，仍以结果事件结束。[工具调用管线](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **I3 审批与审计归属同一调用。** 审批请求、调用与结果记录、审计事件都归属同一调用身份。[审批分派与审计](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/approval.md#dispatch-and-audit)

组件比较驱动生产工具管线，覆盖 I1、I2。I3 由真实 Web 用例观察，与模型预测比较，并由独立 judge 判定。
