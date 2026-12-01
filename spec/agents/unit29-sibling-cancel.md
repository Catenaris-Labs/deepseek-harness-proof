# 单元 29 · 兄弟子会话复用调用 ID 时的取消与迟到结果

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。两个本地子 agent 在各自会话里以同一调用 ID 调用同一个工具，用户只停止其中一个。[历史报告](../../docs/history/agents/unit29-sibling-cancel.md)

- **K1 停止只作用于选中的子会话。** 用户中断只寻址该子会话；兄弟会话的调用不受影响，按自己的结果正常完成。[子会话的用户中断](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#use-this-package)
- **K2 已开始的工具体排空后记为中止。** 取消不会抛弃已经开始的工具体；它返回后，这次调用的结果是 `ABORTED`，即使工具体返回了成功值。[工具体的取消排空](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L255)
- **K3 结果按会话归属。** 两个会话共享调用 ID 时，每个结果只属于发起它的会话，不得带上另一个会话的返回值。[子 agent 会话](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#use-this-package)

组件比较在一条真实工具管线上运行两个共享调用 ID 的调用，覆盖 K1–K3 的工具结果部分。真实 agent 管理器与父收件箱由 Chrome 用例检查。
