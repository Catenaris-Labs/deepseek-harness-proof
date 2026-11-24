# 单元 33 · 同轮复用 callId 时恢复尚未落盘的第二个结果

在 `2e39e70` 加单元 21、23、25、30、31 的本地补丁上，一条真实 Web Host / Chrome 回归通过。同一轮分两步调用 `unit32_probe`，两次都使用 `u33-reused`。第一张卡保留原结果，第二张卡展开后说明结果未知。整页刷新后逐卡相同，恢复期间没有自动重跑工具。[端到端测试](../../../evidence/recovery/unit33-interrupted-step/interrupted-step.e2e.ts)

| 观察点 | 第一步 · ARG_ALPHA | 第二步 · ARG_FRESH |
| --- | --- | --- |
| 旧 Host 被杀前 | 工具执行一次，调用和成功结果 `RESULT_ALPHA` 均已落盘 | 工具执行一次，已返回 `RESULT_FRESH`。只有调用落盘 |
| 新 Host 冷读原会话 | 原始结果事件连同来源序号原样保留 | 补一条 `TOOL_OUTCOME_UNKNOWN`，来源是第二个 `tool/call` 的序号 |
| Chrome 首次打开及刷新 | 卡片状态为 `ok`，展开显示 `ARG_ALPHA`、`RESULT_ALPHA` | 卡片状态为 `error`，展开显示 `ARG_FRESH` 和 “Its outcome is unknown” |

**崩溃时点。** 工具体在独立文件中追加 PID、调用 ID 和参数。第二次工具成功返回指定值后，测试钩子等待会话刷盘，通知父进程并暂停向调用方交还结果。父进程读回 JSONL，确认有两个调用、只有第一个的结果且轮次尚未结束，再对该测试 Host 发出 `SIGKILL` 并等待退出。独立文件在整个测试中只出现两行，都来自旧 PID。[工具体](../../../evidence/recovery/unit32-call-restart/probe.mjs) · [暂停点](../../../evidence/recovery/unit33-interrupted-step/barrier.mjs)

**恢复与落盘。** 新 PID 的 `session/events` 保留完整旧日志前缀，在尾部依次补结果、步骤结束和 `interrupted` 轮次终态。首次只读时磁盘仍是旧前缀。用原 requestId 再次提交并刷盘后，物理日志保留上述修复和正常的 `session/end-seed` 标记，轮次已停止。再杀掉这个 Host，第三个 PID 冷读到同一份已修复日志。受控模型服务全程只收到旧 Host 的两次请求，第二次带有第一步的结果。[Host 测试辅助代码](../../../evidence/shared/web-host.ts)

**证明范围。** 4 条 Lean 定理覆盖同一会话内已记录启动的调用。模型按调用事件序号查找已有结果，只为缺失的第二个结果追加未知记录。恢复计划不分派工具，再次恢复已结算的两条调用时计划为空。卡片按轮次、步骤和调用 ID 取值，两个步骤分别显示原结果与未知。真实观测通过 Lean 判定。另有 6 条反向检查，分别模拟漏补结果、错挂到第一步、捏造第二步成功、覆盖第一张卡、刷新后对调卡片和再次执行工具，均被拒绝。[Lean 规格与判定器](../../../lean/properties/recovery/unit33-interrupted-step/Unit33/Proofs.lean)

这里的“未知”描述 Host 从日志能确定的事实。测试通过独立探针知道工具已执行，但这个返回值在崩溃时只存在于旧进程内存。测试使用本机受控模型、真实 CLI Web Host、JSONL 和 Chrome，范围限于进程被强制终止；没有模拟机器断电或外部服务自行重试。

在已构建且带上述补丁的上游检出旁运行：

```sh
./unit33-interrupted-step/run.sh --reporter verbose
```
