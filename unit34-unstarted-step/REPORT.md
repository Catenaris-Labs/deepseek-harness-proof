# 单元 34 · 同轮复用 callId，第二步已声明但尚未启动

在 `2e39e70` 加单元 21、23、25、30、31 的本地补丁上，真实 Web Host 与 Chrome 冷恢复回归通过。第一步执行一次并保留 `RESULT_ALPHA`。第二步已声明同一个 `u34-reused`，工具体执行次数为零。恢复时 Host 为第二步补一条 `TOOL_NOT_STARTED`，以 `interrupted` 结束轮次。[真实回归](unstarted-step.e2e.ts)

| 证据 | 第一步 | 第二步 |
| --- | --- | --- |
| 强杀旧 Host 前的 JSONL | 有声明、`tool/call`、成功结果，结果来源是本步的调用事件 | 有声明，含 `unit32_probe` 和 `ARG_FRESH`。没有本步的 `tool/call` 或结果 |
| 新 Host 的恢复日志 | 整个旧前缀逐事件相同 | 合成结果保留第二步的轮次、步骤和 callId，错误码是 `TOOL_NOT_STARTED`，没有 `sourceEventSeqs` |
| Chrome 首次打开及整页刷新 | 卡片为 `ok`，显示 `unit32_probe`、`ARG_ALPHA` 和 `RESULT_ALPHA` | 卡片为 `error`，展开说明工具在 Host 记录启动前被中断。工具名字段为空，展开内容中没有 `ARG_FRESH` |
| 独立文件里的工具执行次数 | 旧 PID 一次，重启后零次 | 强杀前和重启后均为零 |

**如何确定崩溃位置。** 旧 Host 在第二步使用测试执行器包裹原生执行器。agent loop 正常追加第二步的 `assistant/message` 后，测试在将该批次交给原生执行器前等待刷盘并停住。父进程从磁盘读回两次声明，确认只有第一步有启动和结果，再发送 `SIGKILL` 并等待旧 PID 退出。两个恢复 Host 都没有安装这个拦截器，即使发生意外调度也能进入工具探针并留下记录。[暂停点](barrier.mjs) · [共享测试辅助代码](../test-support/step-crash.ts)

**恢复持久性。** 新 PID 首次通过 `session/events` 冷读时，磁盘仍保留原前缀，返回的视图追加结果、步骤结束和轮次结束。用原 requestId 触发可写恢复并刷盘，JSONL 包含同一份修复和正常的 `session/end-seed` 标记。再次强杀并用第三个 PID 打开，完整事件序列相同。模型服务全程只收到旧 Host 的两次请求。Chrome 显示自然语言说明，结构化错误码来自日志。

**Lean。** 对同一会话中两个不同步骤，模型按轮次、步骤和调用 ID 匹配声明、启动与结果。4 条定理证明只为未启动的第二个声明补结果、两步已结算后重复恢复为空、修复计划不分派工具，以及第一张卡保留已结算的值、第二张卡单独显示未启动。真实观测通过 Lean 判定。8 条反向检查分别漏掉第二个声明、伪造第二次启动、漏补结果、借用第一步的调用来源、改判结果未知、覆盖第一张卡、刷新后对调卡片和在新 PID 执行第二个工具，均被拒绝。[Lean 模型和证明](lean/Unit34.lean)

使用本机受控模型服务、标准 Web 配置、JSONL 会话和真实 Chrome。此例覆盖声明已刷盘、原生批次尚未开始的进程崩溃。单元 33 覆盖第二个工具已返回但结果尚未落盘的另一侧边界。[单元 33 报告](../unit33-interrupted-step/REPORT.md)

在已构建并带上述补丁的上游检出旁运行以下命令。

```sh
./unit34-unstarted-step/run.sh --reporter verbose
```
