# 单元 46 · 断线、同请求重投、停止与崩溃的组合

在实际 Web Host 上提交一个有可观测文件效果的请求。观察工具已写入后断开 WebSocket，在 Host 仍运行时重投同一 requestId，再发起停止。确认运行中的工具收到取消信号后，分别在工具结算前和结算后 SIGKILL。每例再连续启动两个独立 Host，重新订阅会话并重复提交原 ID。[真实 Host 与 WebSocket 用例](../../../evidence/turns/unit46-stop-crash-redelivery/stop-crash-redelivery.e2e.ts)

| 强杀时点 | 原轮次恢复后的终态 | 原工具结果 |
| --- | --- | --- |
| 工具已收到停止信号，仍未返回结果 | interrupted | TOOL_OUTCOME_UNKNOWN |
| 工具排空，取消已写入日志 | aborted | ABORTED |

两例都保留原 requestId、原用户消息 ID 和完整旧日志前缀。两次冷启动后均只有一个用户录入、一次模型请求、原 PID 的一次文件写入、一个工具结果。结果来源序号精确指向原调用。8 次反向检查被拒绝。

Lean 用一个 requestId 和一个已开始的工具建模。deliver 对应同一 ID 的提交与重投，stop 对应已送达的取消信号，drain 对应取消结果落盘，crash 对应强杀及恢复，disconnect/reconnect 对应订阅连接变动。5 条定理证明任意长度动作序列的受理数上界、重投幂等、连接变动对执行状态的独立性，以及两种停止/崩溃交错的终态。[Lean 规格](../../../lean/properties/turns/unit46-stop-crash-redelivery/Unit46/Proofs.lean)

运行 `./unit46-stop-crash-redelivery/run.sh --reporter verbose`。模型针对同一 ID 的重复投递；两个集成用例在各自设定的落盘边界采样，不构成对所有 TypeScript 交错的等价证明。
