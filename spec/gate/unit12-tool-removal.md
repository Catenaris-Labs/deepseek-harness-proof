# 单元 12 · 工具移除与会话投影停用

目标为上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。从已选择 Auto 的真实 Web 会话发起调用。主模型和审核模型的响应固定，工具操作局限于临时工作区。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

- **T1 工具移除。** 同一轮卸载工具插件后，后续模型请求刷新工具声明并记录 `tool-removal`。如果 Bash 尚在等审核，晚到允许也不能执行已撤销的绑定。 [AgentLoop 的工具变更记录](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L698) · [派发前重新解析](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L277)
- **T2 剩余调用。** 卸载单个工具插件时，活跃轮次、权限预设和会话投影服务仍有效。仍然注册且通过审核的 `write`、`read` 可以在同一轮执行。
- **T3 投影服务显式停用。** 停用 Host 的共享投影服务可撤销依赖它的 AgentLoop。若轮次以 `aborted / disposed` 结算，挂起审核的晚到允许不能使调用执行，该轮也不能开始新的调用。 [AgentLoop 的销毁路径](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/index.ts#L494)
- **T4 区分旧上下文与有效调用。** 停用后对旧权限上下文直接取 `sessionProjections` 应记录 Cordis 的实际异常。保留的投影句柄仍可读到最新权限事件。旧 getter 的错误、工具结果的结构化错误以及轮次的终止原因分别核对。 [投影句柄约定](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/session/session-projection/README.md)

[Lean 模型](../../lean/properties/gate/unit12-tool-removal/Unit12/Proofs.lean)区分工具注册、投影服务、权限预设和轮次状态。浏览器将真实的调用 ID、工具移除事件、错误码和文件效果交给判定器。投影停用用例恢复依赖后从持久化存储读取终止事件和最后一条工具结果。三个 Web 用例的观察与模型预测比较，并由独立 judge 判定 T1–T4。
