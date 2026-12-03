# 单元 21 · Host 崩溃与冷恢复

这里记录原始上游基线。应用修复后的结果见[回归报告](unit21-host-crash-recovery-fix.md)。

在上游 `2e39e70`（`0.2.2-rc.5`）上确认了一处请求丢失。请求已入队，Host 在取走它之后、写入 `user/message` 之前崩溃。重启后用原 `requestId` 重试仍返回 `accepted: true`，但队列为空。再发送一条新消息唤醒会话，模型只收到新消息，原请求没有执行。Lean 编译通过 13 条定理。五个真实 Host 用例中，四个符合规格，一个稳定复现此偏差。[规格](../../../spec/recovery/unit21-host-crash-recovery.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 强制终止 Host 的位置 | 冷恢复观测 |
|---|---|
| 请求已入队，前一轮仍忙，尚未领取该请求 | 原请求以同一个 `requestId` 和消息 ID 留在队列。用原 ID 重试只取得受理回执。新输入唤醒会话后，原消息只录入一次，只启动一次对应的模型请求。 |
| 已领取请求，尚未写入 `user/message` | **违反规格。** 原入队和出队记录都保留，待办请求和用户消息均缺失。原 ID 仍收到受理回执，后续唤醒也不会处理原消息。 |
| `tool/call` 已落盘，目标 Bash 尚未启动 | 原先已完成的 Bash 输出和文件标记保留。目标文件标记不存在，目标调用被补记为 `TOOL_OUTCOME_UNKNOWN`。同批后续调用尚无 `tool/call`，记为 `TOOL_NOT_STARTED`。 |
| 目标 Bash 已追加文件标记，`tool/result` 尚未落盘 | 目标标记原样保留且只出现一次。目标调用仍收到 `TOOL_OUTCOME_UNKNOWN`，同批后续调用收到 `TOOL_NOT_STARTED`。 |
| 全部工具结果已落盘，轮次尚未结束 | 三条原始工具结果、调用归属和三个文件标记完整保留。恢复只关闭活跃步骤与轮次。 |

五例的未完成轮次均以 `interrupted` 结束。只读历史先在内存中提供修复视图，随后通过原请求 ID 打开可写会话时，修复写入磁盘并保留原日志前缀。再次杀掉 Host 后，第三个进程读到相同的日志，未重复写入终态，且在显式提交新消息之前没有发出新的模型请求。后续模型请求带上保存或修复后的工具结果。真实 Bash 产生的文件标记也逐段独立读取，没有出现额外写入。[端到端用例](../../../evidence/recovery/unit21-host-crash-recovery/host-crash-recovery.e2e.ts)

请求丢失窗口出现在 `inbox.claim` 到 `user/message` 落盘之间。`claim` 写出队变更。冷启动的受理去重扫描仍能从原入队记录找到 `rpcId`，所以重试返回受理。此时原消息已从待办投影移除，历史也没有对应用户消息。[领取](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/agent-loop/src/inbox.ts#L108) · [执行步骤](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/agent-loop/src/agent.ts#L289) · [受理去重](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/api/session-controller/src/commands.ts#L392)

## Lean 与复现

Lean 证明恢复保留已有用户消息、工具调用、持久结果和外部副作用状态，未完成轮次进入明确终态，重复恢复得到同一状态。两个工具状态的关键边界是 `tool/call` 和 `tool/result`，一个已记录调用但没有结果的日志只能得到未知结果，即使外部文件已经改变。对应输入的定理要求恢复未写入用户消息的已领取请求。用例将日志、文件和模型历史的实测观察交给 Lean 判定器。领取窗口的用例要求判定器针对原请求丢失给出 `reject`，所以测试运行器显示五例通过。[Lean 模型与判定器](../../../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean)

按根目录说明准备上游检出、依赖和 Lean，再运行以下命令。

```sh
(cd upstream && pnpm run build:artifacts)
DSH_UNIT21_EXPECT_CLAIM_LOSS=1 ./unit21-host-crash-recovery/run.sh --reporter verbose
```

每例通过真实 `dsh web` CLI 启动三个独立进程，沿用同一个临时持久化目录，对前两个进程送出 `SIGKILL` 并检查退出信号。用例调用生产 Web HTTP API，独立读取物理 JSONL 和工作区文件。本地 SSE 服务只提供确定的模型输出，检查点插件只在生产钩子定点等待并要求刷盘。覆盖范围为 macOS 上进程被强制终止时已经刷盘的未压缩 JSONL、普通会话和 Native Bash 文件副作用。系统断电、日志尾部撕裂、后台任务跨重启和模型收到未知结果后自主选择下一步均未纳入本次验证。[检查点插件](../../../evidence/recovery/unit21-host-crash-recovery/crash-barrier.mjs)
