# 单元 28 · 同一父 agent 下的子调用归属

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是同一父 agent 通过生产委派工具派生的两个本地子 agent。它们在各自的会话中复用同一个工具名和调用 ID。[历史报告](../../docs/history/agents/unit28-sibling-agents.md)

- **C1 调用按会话与调用 ID 归属。** 子会话各自记录自己的工具调用与结果；两个子会话使用相同的调用 ID 时，结果仍只属于发起它的会话。[子 agent 会话与委派](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#use-this-package) · [工具结果的调用 ID](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/persistence-catalog.md)
- **C2 完成通知标明实际完成者。** 子任务结算时，父 agent 收到一条完成通知，其 `senderSessionId` 是完成的那个子会话。[完成通知](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#use-this-package) · [`subagent-settled` 来源](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/persistence-catalog.md)
- **C3 通知携带该子任务捕获的结果。** 父通知保留该子任务结算时捕获的执行结果，即它的最终回复，按结算顺序送达，每次结算一条。[结算结果与父通知](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#use-this-package)

组件比较从已结算的子日志生成父通知，覆盖 C2 和 C3。C1 由真实 Chrome 用例观察，与模型预测比较，并由独立 judge 判定；Lean 定理另行证明。
