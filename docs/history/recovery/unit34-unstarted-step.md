# 单元 34 · 同轮复用 callId，第二步已声明但尚未启动

在 `2e39e70` 加单元 21、23、25、30、31 和本单元的本地补丁上，真实 Web Host 与 Chrome 冷恢复回归通过。第一步执行一次并保留 `RESULT_ALPHA`。第二步已声明同一个 `u34-reused`，工具体执行次数为零。恢复时 Host 为第二步补一条 `TOOL_NOT_STARTED`，以 `interrupted` 结束轮次。[真实回归](../../../evidence/recovery/unit34-unstarted-step/unstarted-step.e2e.ts)

| 证据 | 第一步 | 第二步 |
| --- | --- | --- |
| 强杀旧 Host 前的 JSONL | 有声明、`tool/call`、成功结果，结果来源是本步的调用事件 | 有声明，含 `unit32_probe` 和 `ARG_FRESH`。没有本步的 `tool/call` 或结果 |
| 新 Host 的恢复日志 | 整个旧前缀逐事件相同 | 合成结果保留第二步的轮次、步骤和 callId，错误码是 `TOOL_NOT_STARTED`，没有 `sourceEventSeqs` |
| Chrome 首次打开及整页刷新 | 卡片为 `ok`，显示 `unit32_probe`、`ARG_ALPHA` 和 `RESULT_ALPHA` | 卡片为 `error`，展开说明工具在 Host 记录启动前被中断。工具名为 `unit32_probe`，展开显示 `ARG_FRESH` |
| 独立文件里的工具执行次数 | 旧 PID 一次，重启后零次 | 强杀前和重启后均为零 |

**如何确定崩溃位置。** 旧 Host 在第二步使用测试执行器包裹原生执行器。agent loop 正常追加第二步的 `assistant/message` 后，测试在将该批次交给原生执行器前等待刷盘并停住。父进程从磁盘读回两次声明，确认只有第一步有启动和结果，再发送 `SIGKILL` 并等待旧 PID 退出。两个恢复 Host 都没有安装这个拦截器，即使发生意外调度也能进入工具探针并留下记录。[暂停点](../../../evidence/recovery/unit34-unstarted-step/barrier.mjs) · [共享测试辅助代码](../../../evidence/shared/step-crash.ts)

**恢复持久性。** 新 PID 首次通过 `session/events` 冷读时，磁盘仍保留原前缀，返回的视图追加结果、步骤结束和轮次结束。用原 requestId 触发可写恢复并刷盘，JSONL 包含同一份修复和正常的 `session/end-seed` 标记。再次强杀并用第三个 PID 打开，完整事件序列相同。模型服务全程只收到旧 Host 的两次请求。Chrome 显示自然语言说明，结构化错误码来自日志。

**修复前后。** 基线提交 `15866bb` 的恢复日志已正确记录未启动。Web 卡片从启动事件取工具名和参数，因此第二张卡这两个字段为空。严格的新回归在旧构建上检出缺失。在新构建上，如果结果为 `TOOL_NOT_STARTED` 且没有调用头，Web 会从同一步内较早的、带持久消息 ID 的最终回复中按 callId 取工具名和原始参数。已有启动记录的卡片继续使用该启动记录。未启动卡的起始时间为空；加载的历史页中缺少声明时，卡片保留空字段，补载声明后可以显示。[显示修复和分页测试](../../../evidence/recovery/unit34-unstarted-step/fix-unstarted-card-head.diff)

**Lean 与回归。** 6 条定理覆盖补写未启动结果、重复恢复为空、恢复不分派工具、采用匹配的启动记录、未启动时取本次声明，以及按步骤保留两张卡各自的工具名、参数和结果。Chrome 的实测参数也进入判定器。修复前，4 条定理和 8 条反向检查记录在基线。修复后，1 条真实 Host／Chrome 回归通过，原有 8 条反向检查和新增 2 条均被拒绝。新增检查分别删掉第二张卡的工具名、在刷新后的第二张卡混入第一步的参数。单元 33 已启动但结果未落盘的相邻回归也通过，保留结果未知的说明。客户端节点测试 105 项通过，包括不同工具名和多个声明的分页场景；构建产物和构建检查均通过。[Lean 规格](../../../lean/properties/recovery/unit34-unstarted-step/Unit34/Proofs.lean) · [Chrome 回归](../../../evidence/recovery/unit34-unstarted-step/unstarted-step.e2e.ts)

使用本机受控模型服务、标准 Web 配置、JSONL 会话和真实 Chrome。此例覆盖声明已刷盘、原生批次尚未开始的进程崩溃。单元 33 覆盖第二个工具已返回但结果尚未落盘的另一侧边界。[单元 33 报告](unit33-interrupted-step.md)

在已有单元 21、23、25、30、31 补丁的检出上，应用本单元补丁并重建后运行。

```sh
git -C upstream apply fix-unstarted-card-head.diff
(cd upstream && pnpm run build:artifacts)
./unit34-unstarted-step/run.sh --reporter verbose
```
