# 单元 43 · 停止一个不响应取消的外部工具

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。生产 AgentLoop 和 Native 工具执行器运行一个工具，工具启动一个真实的 Node 子进程；子进程先写入 `before`，放行后写入 `after` 并退出。工具收到 AbortSignal，但它调用的外部操作没有取消接口。三种时序：子进程等待时取消、写完 `after` 后取消、不取消。[历史报告](../../docs/history/turns/unit43-external-stop.md)

- **X1 取消送达运行中的工具。** 取消轮次时，正在运行的工具体的信号立即变为已取消。[工具取消](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **X2 取消等待工具体结束。** 工具体返回之前，日志里没有这次调用的结果，也没有轮次终态；外部操作照常完成它的写入。[工具取消](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **X3 取消后的成功变为 ABORTED。** 工具体在取消后成功返回时，原调用记一条 `ABORTED` 结果，来源为它的 `tool/call`，不含返回值；轮次以 aborted 结束，不再请求模型。之后再次取消不改变日志。[工具取消](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **X4 不取消时照常完成。** 不取消时记一条成功结果并带返回值，模型继续下一步直至 completed。[工具执行](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)

组件比较在 vitest 中驱动生产 AgentLoop 和真实子进程，在每次写入、取消和结束后读取会话日志、信号和文件。X1–X4 都在这条轨迹中观察。
