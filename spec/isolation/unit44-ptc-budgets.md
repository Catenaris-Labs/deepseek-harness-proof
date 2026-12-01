# 单元 44 · Node PTC 输出预算与运行期限

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是生产 Node PTC 运行时对程序输出的合并预算 `maxOutputBytes` 和运行期限。[历史报告](../../docs/history/isolation/unit44-ptc-budgets.md)

- **B1 保留有序前缀。** 输出到达预算时，运行时保留按顺序的文本与图片前缀，丢弃其后的输出。最后一项文本可以只保留一段前缀。[输出预算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#use-this-package)
- **B2 截断后不再接纳输出。** 一旦截断，后续输出全部丢弃，并设置 `outputTruncated: true`；截断本身不使执行失败，后续宿主回调照常执行。[输出预算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#use-this-package)
- **B3 按序列化字节计量。** 预算计量序列化后的日志以及完成值或诊断信息；保留的输出序列化后不超过预算。[输出计量](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#use-this-package)
- **B4 诊断信息优先。** 结算时完成值和失败诊断在合并预算中优先，保留的输出前缀可能因此变短；过长的诊断被截断，失败类型不变。[输出预算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#use-this-package)
- **B5 期限到达时保留此前的输出。** 超时结果保留已捕获的输出；停止请求之后产生的输出被丢弃，超时后的回调不执行。[运行期限](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#use-this-package)

组件比较驱动生产 `OutputLedger`，覆盖 B1–B4。B5 和真实工作进程由运行时用例观察，与模型预测比较，并由独立 judge 判定 B1–B5。
