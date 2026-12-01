# 单元 50 · Node PTC、固定资源代理与非回环目的端

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。参考部署在 macOS 上用 workspace-write 文件策略和单元 8 的 Seatbelt 提供方运行 per-call 的 Node PTC：Worker 只获准连接一个回环代理端口，代理只为一个固定资源访问预配置的上游地址。上游绑定本机私有网卡地址。[历史报告](../../docs/history/isolation/unit50-ptc-network.md) · [单元 8](unit8-network-isolation.md)

- **P1 直连被内核拒绝。** Worker 直接连接非回环的目的地址时，套接字被拒绝（EPERM 或 EACCES），代理和目的服务都收不到请求；同一地址从 Host 可以正常读取。[单元 8 网络隔离](unit8-network-isolation.md) · [PTC 运行时](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md)
- **P2 获准资源经代理送达。** Worker 经代理读取固定资源时，代理收到一次请求并向目的服务转发一次，Worker 收到目的服务的标记。[单元 8 网络隔离](unit8-network-isolation.md)
- **P3 未列出的资源被代理拒绝。** Worker 经代理请求其他路径时，代理收到请求并返回 403，不向目的服务转发。[单元 8 网络隔离](unit8-network-isolation.md)

组件比较在 vitest 中驱动真实 Node PTC 工作进程、Seatbelt、本地代理和目的服务，读取各跳的请求和 Worker 的结果。P1–P3 都在这条轨迹中观察。
