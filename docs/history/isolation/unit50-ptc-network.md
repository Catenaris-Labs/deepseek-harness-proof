# 单元 50 · Node PTC、固定资源代理与非回环目的端

**部署规格。** 在 macOS 上使用 workspace-write 文件策略和单元 8 的 Seatbelt 提供方，Node PTC 以 per-call 模式运行。Worker 只获准新建到指定回环代理端口的 TCP 连接。代理只为一个固定资源访问预配置的上游地址；其他路径返回 403。上游绑定本机私有网卡地址，接受来自本机且携带一次性标记的测试请求。代理的发起权限与 Worker 的套接字权限属于不同进程。[实机部署与用例](../../../evidence/isolation/unit50-ptc-network/ptc-network.spec.ts)

| Worker 发起的请求 | 代理收到 | 目的服务新增请求 | Worker 结果 |
| --- | --- | --- | --- |
| 直接连接非回环测试服务 | 0 | 0 | 内核返回 EPERM 或 EACCES |
| 通过代理读取获准资源 | 1 | 1 | 收到目的服务的随机标记 |
| 通过代理读取未列出的资源 | 1 | 0 | HTTP 403 |

每例先从 Host 到完全相同的目的地址实际读取标记。三条真实 Node 工作进程轨迹通过，3 条 Lean 定理说明交付要求两跳同时符合部署规则，9 次反向判定被拒绝。[Lean 模型](../../../lean/properties/isolation/unit50-ptc-network/Unit50/Proofs.lean)

运行 `./unit50-ptc-network/run.sh --reporter verbose`。测试需要 macOS Seatbelt 和本机私有 IPv4 网卡。只验证本机非回环服务和固定资源代理，未测试公网对端或通用转发代理。此处的按端口约束由参考部署添加。
