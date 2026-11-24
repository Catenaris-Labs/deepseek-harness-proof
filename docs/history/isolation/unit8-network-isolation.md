# 单元 8 · macOS Bash 网络隔离

在 macOS 27.2（arm64）和 DeepSeek Harness `2e39e70` 上，**9 条 Lean 定理构建通过，80 组真实 Seatbelt 用例和 Lean 模型零差异**。这是一项附加部署规格，针对本机原生 `bash`，允许列表只包含明确授权的回环 TCP 目的端口。[部署规格](../../../spec/isolation/unit8-network-isolation.md)

## 部署和证明

[参考部署](../../../evidence/isolation/unit8-network-isolation/network-seatbelt.ts)使用 dsh 原生文件沙箱生成的 Seatbelt 配置，在其上追加默认拒绝和逐端口的回环 TCP 规则。受限命令由绝对路径 `/usr/bin/sandbox-exec` 启动。端口表由可信宿主配置。Bash 的工具守卫拒绝显式 `sandbox_permissions` 和当前模式为 `danger-full-access` 的调用。预期的 Seatbelt 配置无法生成时，不启动子进程。

[Lean 模型](../../../lean/properties/isolation/unit8-network-isolation/Unit8/Proofs.lean)对任意端口表和端点证明了：允许精确要求回环、TCP、有效端口和列表命中；空表或未列出的端口不能获得授权；删掉端口不会增加权限。它还证明了拒绝扩大权限、沙箱不可用不进入受限启动，以及在模型的活服务假设下，只有获准连接才会被服务收到。

## 真实连接结果

[Probe](../../../evidence/isolation/unit8-network-isolation/probe.ts)在每组启动两个受控监听服务，先从宿主连通两者，再通过真实 dsh Bash 逐个连接。每组按允许列表、IPv4 或 IPv6、前台或后台、权限或故障场景变化。客户端读取响应或记录内核错误，服务端独立记录 TCP 建连与收到的标记。后台用例在 job 终态后采样。

| 用例 | 观测结果 |
|---|---|
| 160 次宿主正对照 | 两个端点在各组均可达，并返回正确标记 |
| 32 次获准的受限连接 | Seatbelt 子进程启动，服务收到连接及预期标记，客户端收到响应 |
| 32 次未获准的受限连接 | Seatbelt 子进程启动，客户端收到内核权限错误，服务收到 0 个连接 |
| 64 次全权限或显式覆盖请求 | 守卫拒绝，0 个子进程启动，服务收到 0 个连接 |
| 32 次无法取得预期 Seatbelt 配置 | 故障通过真实执行路径返回，0 个子进程启动，服务收到 0 个连接 |

在最后一组中，测试给原生提供方配置了错误的 runner 类型，以验证参考部署拒绝这种配置。结论限于此配置和受测路径，未覆盖任意网络协议、代理、非回环地址、Host 插件、PTC 或其他平台。Lean 的端点模型覆盖地址与协议分类；上述真实网络证据限于直连回环 TCP。

## 复现

准备根目录 README 中的固定上游版本、smh 和 Lean 4.36.0。需在能启动 Seatbelt 且能绑定本机回环端口的 macOS 环境中运行。初次检查使用 smh `ebb170b`。从仓库根目录执行：

```sh
(
  cd evidence/isolation/unit8-network-isolation &&
  (cd lean && lake build) &&
  ../../../semantic-modeling-harness/bin/smh check smh.json --report report.json
)
../semantic-modeling-harness/bin/smh trace check evidence/isolation/unit8-network-isolation/trace.json --root upstream
```
