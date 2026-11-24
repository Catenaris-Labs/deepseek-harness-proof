# 信任基础与部署边界

这里的“有实测”表示指定的生产入口在列出的输入和部署上给出了该观测。“未验证”表示将这项假设用于其他部署还需要证据。Lean 的全称定理约束模型中的所有相应输入。运行时证书把一次独立实测的输出写成 Lean 全函数，再对整个声明域核对。它依赖探针准确地传入事件、采样状态和编码结果。

| 环境假设 | 证据与适用范围 | 尚未验证 |
| --- | --- | --- |
| 使用指定的源码、补丁和工具链 | 默认检查校验固定的 smh 版本及 Lean 接口，比较工作树与补丁序列。录制在临时目录分别构建零补丁和九补丁 Host，再检查源码差异。[基线检查](../test-support/apply-fixes.sh) · [构建与回放](../test-support/check-recorded-cases.py) | 编译器、Node/V8、依赖包、操作系统及处理器本身的实现正确性。 |
| 内核可以核查证明，观测表忠实反映运行 | 包内定理逐项审计传递公理，允许 propext、Classical.choice、Quot.sound。有限域函数的每个分支由探针输出构造。单元 31 删除一个输入或改动一个结果时证书失败。[公理检查](../test-support/check-lean-models.py) · [证书生成器](../test-support/runtime_certificates.py) | Lean 内核、探针、JSON 编解码和采样屏障的端到端形式验证。 |
| 已发布的后台任务拥有独立的取消信号 | 原版与修复版 Web Host 均用同一个 job ID 读取运行状态和输出。发起调用停止后，任务仍接受非空输出，正常完成后缓冲区保持原值。单元 40 另从 WebSocket 观察游标和终态。[录制](../test-support/system-stop.e2e.ts) · [模型定理](../model/Model/FullSession.lean) · [上游契约](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/docs/cookbook/adding-a-tool.md) | 此录制限于已登记的进程内 job。前台工具、显式 job kill、owner 销毁和服务卸载有各自的生命周期。 |
| 会话级写授权由工具和文件提供方执行 | 单元 7 遍历 24 种配置，通过实际写工具调用、被保留的策略对象和独立磁盘读取观察拒绝后的内容。这里验证的是工作区文件提供方。单元 6 用单独的 Bash 探针检查准备或启动失败时命令标记不出现。[文件写入证书探针](../isolation/unit7-session-isolation/probe.ts) · [启动失败](../isolation/unit6-sandbox-failure/fail-closed.test.ts) | 所有系统调用、硬链接、符号链接竞态、挂载点或 ACL 组合上的拒写保证。 |
| 允许列表由可信宿主配置，目标是可达的 TCP 回环服务 | 单元 8 在 macOS Seatbelt 参考部署上先从 Host 连通监听器，再从受限 Bash 核对进程启动、收发和服务端计数。实际端口由 OS 分配。单元 50 另有配置了代理的部署。[单元 8](../isolation/unit8-network-isolation/REPORT.md) · [单元 50](../isolation/unit50-ptc-network/REPORT.md) | Windows restricted-token/ACL、Linux bwrap / Landlock 上的同等行为，非回环网络与其他协议。单元 8 的端口规则由参考部署追加。[上游平台选择](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/sandbox/sandbox-local/README.md#runner-selection) |
| 普通文件被原子替换后，持有的描述符仍指向原 inode；原地覆写则作用于当前目录项 | 真实文件描述符套件逐步比较设备号、inode、两处内容及已复制的快照。进程模型的 `inode_survives` 量化任意旧代际和任意长度的后续操作。[描述符差分](../test-support/compare-descriptors.mjs) · [进程定理](../model/Model/ProcessIO.lean) | 网络文件系统、inode 回收、进程掉电与介质损坏、任意文件类型的同等行为。 |
| 一条健康、已建立的 TCP 流按序交付成功写入的字节 | 两个实际回环套接字在 720 种时序下核对写入、部分读取和半关闭。在接收侧用 peek 观察 EOF。模型证明已发送字节等于已读和待交付两段拼接。[进程差分](../test-support/compare-process-io.py) · [守恒定理](../model/Model/ProcessIO.lean) | 对端重置、永久中断、拥塞下的完成时限及跨机器故障恢复。 |
| 文件提供方忠实返回元数据与成功读取的字节，稳定的响应保有其快照 | 单元 25 的证书向生产 HTTP 路由分别供给 stat 和 read 结果，区分版本重定向与响应字节。另有生产文件服务、真实临时文件与 Chrome 下载回归。SHA-256 的输入是原始字节。[路由证书探针](../test-support/record-file-versions.mjs) · [真实文件差分](../test-support/compare-session-files.mjs) · [Chrome](../isolation/unit25-revocation/REPORT.md) | 哈希无碰撞、远端存储一致性、代理缓存和 CDN 的实际行为。 |
| 模型中的一个事件对应实现中一个不可分的操作 | 逐事件清单列出每个模型事件对应的上游代码、写入的记录以及记录之间是否隔着 `await`。崩溃原子性由前缀扫描检查：两条基线上 126 份真实 Host 日志的每个记录前缀和每个部分修复都用生产冷恢复打开。插话把一个逻辑操作写成两条记录，已拆成两个模型事件（第 8 项）。交错原子性依据读写共享状态的片段内没有 `await`，或由 system-stop 的 60 种调度覆盖。[事件原子性](EVENT-ATOMICITY.md) · [前缀扫描](../test-support/crash-prefix-sweep.ts) | 扫描场景以外的日志、不同会话停在不同前缀的组合、关闭 Host 过程中追加的记录，以及中间隔着 `await` 的操作的全部交错。 |
| 日志到系统模型的投影在其前提内使用 | `journal_projects_to_system` 要求调用的公开 ID 等于工具调用 ID、同一会话内审批票据唯一、领取来自同一个 inbox。ID 复用另由会话层的 `stopped_occurrence_survives_reuse` 等定理覆盖。[投影](../model/Model/JournalSystem.lean) · [复用](../model/Model/RetiredCall.lean) | 前提之外直接套用系统模型的结论。 |
| 冷恢复可读取已经持久化的有序日志前缀 | 单元 21 的控制器重试与 inbox 投影同时核对首次受理的两个 ID。单元 23 的生产 closer 读取决定列表。另有实际 Host 进程终止、重启及旧浏览器答复的回归。[队列恢复](../recovery/unit21-host-crash-recovery/REPORT.md) · [审批恢复](../approval/unit23-approval-host-crash/REPORT.md) | 文件系统在断电时对未同步写入的保证、被破坏的日志、外部系统对未落盘工具效果的幂等性。 |
| 身份、审批与客户端事件按各接口契约传入 | 单元 5 用真实 SDK transport、独立的 session/call 标识和四步交错比对。单元 24 用两个 Web 身份核对审批与文件授权。浏览器窗口的挂载代际来自客户端接口。[SDK](../approval/unit5-approval-binding/probe.ts) · [跨身份测试](../isolation/unit24-web-identity/REPORT.md) · [挂载代际](../approval/unit15-approval-recovery/lean/Unit15.lean) | 外部 SSO、任意中继、全局 ID 分配永不碰撞，以及仅凭持久日志重建浏览器私有状态。 |
| 模型流、插件、外部工具及调度器可在指定屏障产生输入 | 录制使用受控模型适配器和真实 Host，能够定位取消、结果、后台输出等事件的先后及归属。单元 43 另观察实际 Node 子进程在停止信号前后的文件效果。[双基线](../test-support/check-recorded-cases.py) · [外部停止](../turns/unit43-external-stop/REPORT.md) | 任意模型或插件的正确性、恶意进程内扩展的隔离、公平调度和无界任务终将完成。 |

每项证书的输入域、基线和观测字段见[逐规格清单](LEAN-MODEL-COVERAGE.md#新增有限域证书)。
