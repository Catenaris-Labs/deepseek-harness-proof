# 单元 39 · 日志撕裂与结果未知后的再次提议

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是普通 JSONL 和 Zstd 两种会话日志在 Host 被强杀后留下的尾部，以及恢复后模型再次提议同一工具。[历史报告](../../docs/history/recovery/unit39-torn-result.md)

- **T1 已提交前缀完整保留。** 崩溃后，已提交前缀中的每条记录都保留；末尾不完整的原始行被丢弃，Zstd 的残帧只贡献其中完整的记录。[持久性与崩溃语义](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-persistence-jsonl/README.md#durability-and-crash-semantics)
- **T2 已提交的损坏不被静默接受。** 完整的已提交帧出现校验、解压或结构错误时，按损坏拒绝。逐行读取的严格模式对无法解析的完整行同样拒绝。[持久性与崩溃语义](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-persistence-jsonl/README.md#durability-and-crash-semantics)
- **T3 可恢复模式不接纳损坏行之后的记录。** 可恢复读取保留第一条无法解析的行之前的已提交记录，此后不再接纳记录。README 把这类行称为可恢复尾部，但没有说明其后还有完整行时何时按损坏拒绝。[当前代际扫描器](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-persistence-jsonl/README.md#durability-and-crash-semantics)
- **T4 结果未知的调用不自动重跑。** 冷恢复后结果未知的调用以 `TOOL_OUTCOME_UNKNOWN` 结算；模型再次提议同一工具时是一次新的调用，需要独立的批准。[冷恢复与结果未知](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/README.md#failure-and-cancellation)

组件比较覆盖 T1–T3 的逐行扫描。T4 和 Zstd 帧由真实 Web Host 用例观察，与模型预测比较，并由独立 judge 判定。

## 问题

- **Q39a**　可恢复模式下，无法解析的完整行（带换行）算可恢复尾部还是已提交损坏？README 一处说完整的已提交帧出错按损坏拒绝，一处提到可恢复尾部可以包含无法解析的行。实现容忍末尾这一行和其后一条完整行，第二条完整行到来时才报损坏。严格读法（无法解析的完整行一律拒绝）在两版各拒绝 10 个组件用例中的 3 个，都是可恢复模式下出现这种行的情况。
