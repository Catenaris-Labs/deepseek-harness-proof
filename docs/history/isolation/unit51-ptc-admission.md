# 单元 51 · Node PTC 启动与宿主回调上限

使用 workspace-write 策略。可用情形运行真正的 Seatbelt 和 Node 工作进程；不可用情形让沙箱提供器在生成启动命令时返回 SandboxUnavailableError。测试观察子进程服务实际收到的命令和宿主回调进入次数。[实现用例](../../../evidence/isolation/unit51-ptc-admission/ptc-admission.spec.ts)

| 条件 | Worker 启动数 | 宿主回调 | 结算 |
| --- | --- | --- | --- |
| 沙箱不可用 | 0 | 0 | sandbox-unavailable |
| 未完成回调上限 1，同一程序发起 2 次 | 1 | 仅 first 进入 | protocol，报告超出上限 |
| 上限 2，发起同样 2 次 | 1 | first 和 second 各一次 | success |

两个真实启动用例同时核对了 Seatbelt 包装命令中 Node 收到的 V8 老生代堆参数，分别为 64 和 128 MiB。这里未通过耗尽内存测量进程 RSS 上限。另用 4 个并发名额和 4096 字节的待处理参数总预算测试三个边界。第一个回调的参数在线路上占 2044 个 UTF-8 字节，两个参数分别发送。

| 第二个参数 | 两次回调的顺序 | 实际进入宿主的回调 | 结果 |
| --- | --- | --- | --- |
| 2052 字节 | 第一个仍在等待 | 两个 | 合计 4096，成功 |
| 2053 字节 | 第一个仍在等待 | 仅第一个 | 合计 4097，协议错误 |
| 2053 字节 | 第一个已返回 | 两个 | 先前占用已释放，成功 |

字节数含该格式的 JSON 编码开销。参数含多字节字符，以字符串长度替代 UTF-8 编码长度的反向观测均被拒绝。6 条 Lean 定理涵盖启动可用性、并发计数、超额一字节以及释放后剩余容量。6 个生产运行时用例通过，共 18 次反向检查。[Lean 模型](../../../lean/properties/isolation/unit51-ptc-admission/Unit51/Proofs.lean)

运行 `./unit51-ptc-admission/run.sh --reporter verbose`。该运行时层的宿主回调与工具策略层的权限审批属于不同观测范围。
