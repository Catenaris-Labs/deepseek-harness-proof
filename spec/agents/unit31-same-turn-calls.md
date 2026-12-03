# 单元 31 · 同一轮的重复调用 ID 与工具卡

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。范围是模型在一个批次中重复使用调用 ID，以及同一轮两步复用调用 ID 时的日志回读与 Web 工具卡。[历史报告](../../docs/history/agents/unit31-same-turn-calls.md) · [问题 #1](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/1) · [问题 #4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4)

- **I1 写入的日志可以回读。** 已写入的会话日志在回读时通过生命周期关系校验：每个声明的调用在批内只出现一次，每个结果对应一个声明的调用，结束时没有悬而未决的调用。[V4 生命周期关系](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-format-v3-to-v4/src/relationships.ts#L377)
- **I2 批内重复的调用 ID 在分派前被拒绝。** 一个批次中重复的调用 ID 不会被分派执行，也不会写出无法回读的日志。[工具批次](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **I3 同一轮不同步骤的调用各自成卡。** 两步复用调用 ID 时，Web 为每一步显示自己的工具卡和结果。[工具卡组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly)

组件比较对回读校验器覆盖 I1 的判定条件。I2 和 I3 由真实 Host 与 Chrome 用例观察，与模型预测比较，并由独立 judge 判定；运行时证书另行检查。
