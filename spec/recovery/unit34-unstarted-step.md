# 单元 34 · 同轮复用 callId，第二步已声明但尚未启动

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。范围是同一轮两步复用调用 ID、第二步已声明但未启动时的冷恢复，以及从这样的日志分叉。[历史报告](../../docs/history/recovery/unit34-unstarted-step.md) · [问题 #3](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/3)

- **F1 分叉原样继承前缀。** 分叉复制到边界为止的源日志前缀，不改动其中的事件，紧接一个继承结束标记。[分叉种子](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/fork.ts#L10)
- **F2 未结算的调用以恢复结果关闭。** 前缀中已启动但没有结果的调用，补一条 `TOOL_OUTCOME_UNKNOWN`，来源指向它的启动事件；只声明未启动的调用补 `TOOL_NOT_STARTED`，不带来源。每条补写的结果保留原轮次、步骤和调用 ID；已有结果的调用不补写。轮次以 `forked` 关闭。冷恢复按同样的分类补写。[分叉种子](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/fork.ts#L10) · [冷恢复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/README.md#failure-and-cancellation)
- **F3 每个结果一张卡。** 子会话的每个结果显示为一张卡，名称和参数来自同一步骤的启动记录或声明；复用调用 ID 的两步各自一张卡。[工具卡组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly)
- **F4 未启动的调用不执行。** 冷恢复后第二步的工具体执行次数为零。[冷恢复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/README.md#failure-and-cancellation)

组件比较对生产 `buildForkSeed` 和 Chat 组装器覆盖 F1–F3。F4 和真实冷恢复由 Web Host 用例观察，与模型预测比较，并由独立 judge 判定 F2–F4。
