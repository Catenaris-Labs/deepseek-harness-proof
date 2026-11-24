# 单元 47 · 本机受控文件服务的交付

Chrome 从真实交付卡请求下载，Host 的 workspace-files 服务挂载生产 `SshFileSystem`。独立 Node 进程运行上游构建的 SSH 文件 helper，两端使用生产 RPC 编解码器。分别用本机管道、经回环 TCP 建立的 SSH 会话承载同一协议。测试连接把交付路径映射到 helper 目录中的源文件。Host 同一逻辑路径始终有一份不同内容、相同长度的可读对照文件。[端到端用例](../../../evidence/delivery/unit47-helper-delivery/helper-delivery.e2e.ts) · [连接与观测](../../../evidence/delivery/unit47-helper-delivery/local-link.mjs)

| 读取时点 | 文件服务观测 | Chrome 观测 |
| --- | --- | --- |
| helper 在线 | 一次 fs.readBytes 返回 262,145 字节随机内容 | 下载一次，名称正确，与 helper 源文件逐字节相同 |
| 元数据已返回，读取字节时关闭 helper | 一次 fs.readBytes 尝试失败 | 显示保存失败，下载事件为零 |

两例均核对独立进程 PID、helper 目标路径与 Host 对照文件。成功时核对 RPC 结果和 Chrome 下载的 SHA-256；失败时本地仍可读取对照文件，浏览器未收到它。3 条 Lean 定理证明文件服务的完整返回值传入交付、服务失败时没有交付、改变 Host 本地副本不会改变结果。两条实测轨迹通过判定，6 次反向检查被拒绝。[Lean 模型](../../../lean/properties/delivery/unit47-helper-delivery/Unit47/Proofs.lean)

回环 SSH 两例使用系统 OpenSSH 客户端和只监听 127.0.0.1 的临时 SSH 服务端。每例生成一对主机密钥和一对客户端密钥，客户端固定主机公钥，服务端验证一次签名，只接受一次启动指定 helper 的命令。两例均核对实际 helper 和 SSH 客户端的 PID 不同。断线用例在读取前关闭客户端连接。两种传输各跑在线与中断两例，共 4 条真实 Chrome 轨迹通过，12 次反向检查被拒绝。[测试端点](../../../evidence/delivery/unit47-helper-delivery/loopback-ssh.mjs)

运行 `./unit47-helper-delivery/run.sh --reporter verbose` 可复跑管道组。完整组需在临时目录安装 `ssh2@1.17.0`（可用 `npm install --ignore-scripts --prefix "$fixture" ssh2@1.17.0`，其中 `fixture` 为临时目录），设置 `DSH_U47_SSH2="$fixture/node_modules/ssh2"` 再执行同一命令。环回测试核验 SSH 握手与密钥认证。跨机路由、生产 SshConnection 的安装和引导流程仍在此测试范围之外。
