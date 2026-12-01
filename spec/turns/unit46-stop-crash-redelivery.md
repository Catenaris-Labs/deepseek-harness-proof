# 单元 46 · 断线、同请求重投、停止与崩溃的组合

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。在真实 Web Host 上提交一个有文件效果的请求；工具写入后断开 WebSocket，Host 仍运行时重投同一 `requestId`，再停止该轮。工具收到取消信号后，分别在结算前和结算后 `SIGKILL`，再连续启动两个 Host，重新订阅并重投原 `requestId`。[历史报告](../../docs/history/turns/unit46-stop-crash-redelivery.md)

- **D1 同一请求只受理一次。** 同一 `requestId` 的每次提交（断线后、停止后、每次重启后）都返回受理，但会话里始终只有一条用户消息，保留原消息 ID 和原 `requestId`；模型只被请求一次。[单元 21 已入队输入](../recovery/unit21-host-crash-recovery.md) · [单元 13](unit13-prompt-dedup.md)
- **D2 断线不改变执行。** 订阅连接的断开和重连不改变会话日志、工具执行或轮次状态。[会话控制](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/README.md)
- **D3 停止与崩溃的终态。** 工具已收到停止、尚未结算时崩溃，冷恢复为原调用记 `TOOL_OUTCOME_UNKNOWN` 并以 `interrupted` 结束该轮；工具排空、取消已落盘后崩溃，保留 `ABORTED` 和 aborted。结果来源为原 `tool/call`。[单元 21 结果未落盘](../recovery/unit21-host-crash-recovery.md) · [工具取消](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package)
- **D4 恢复不重跑。** 两次冷启动都保留完整旧日志前缀，工具只在第一个 Host 执行一次。[单元 21](../recovery/unit21-host-crash-recovery.md)

组件比较驱动三个真实 Host 进程、WebSocket 订阅和本地模型服务，在每次投递、断线、停止、排空、崩溃和重连后读取日志、工具效果和模型请求。D1–D4 都在这条轨迹中观察。
