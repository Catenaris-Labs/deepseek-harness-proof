# 单元 27 · 多 agent 并发与 PTC 调用层级

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。同一个 Web Host 上两个会话并发调用同一组工具，根调用 ID 相同。路径分四种：普通工具、标准 PTC、两层和三层具名程序组合。[历史报告](../../docs/history/agents/unit27-concurrent-lineage.md)

- **P1 会话之间结果隔离。** 两个会话即使复用同一个根调用 ID，各自的工具体、模型收到的工具结果和落盘结果也只属于本会话，内容是本会话的标记。Agent 为调用提供作用域，并在自己的日志中记录根调用和结果。[工具执行](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **P2 子调用的父子关系。** PTC 新建的子调用 ID 为 `<parent>:ptc:<n>`。每个子调用的开始与结束记录都指向直接父调用，根调用 ID 沿整条链保持为最初的根。[PTC mode](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/README.md#ptc-mode) · [单元 49 K3](../gate/unit49-tool-contract.md)
- **P3 守卫看到本调用的作用域。** 一条路径上的每一层调用都带同一个 agent 和同一个步骤工具集，父 token 是上一层的执行 token。两个会话的 agent 和工具集互不相同。[工具执行](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package) · [单元 49 K3](../gate/unit49-tool-contract.md)
- **P4 结果由叶子向根返回。** 嵌套调用按开始的相反顺序结束；外层结果在内层结果之后落盘。[PTC mode](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/README.md#ptc-mode)
- **P5 等待互不阻塞。** 一个会话的工具体挂起时，另一个会话可以进入、完成并收到自己的最终回复；挂起的会话在放行前不收到结果。

组件比较驱动真实 Web Host 和两个 Chrome 页面，按固定时序放行两个工具体，并在每个检查点读取两份会话日志。P1–P5 都在这条轨迹中观察。
