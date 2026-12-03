# 单元 32 · 重启后继续会话与恢复工具卡片

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。轮次已有终态并刷盘后，对 Host 发送 `SIGKILL`，用同一会话目录启动新的 Host 进程，Chrome 用新的浏览器上下文打开原会话。两个场景：同批两次声明同一调用 ID 被拒绝；同一轮分两步复用调用 ID。[历史报告](../../docs/history/recovery/unit32-call-restart.md)

- **K1 冷读回原日志。** 新 Host 通过 `session/events` 读回的历史与崩溃前的落盘日志和崩溃前接口返回的历史逐事件相同；崩溃不改动已落盘日志。[读取日志](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/README.md#read-the-log) · [单元 21 已落盘结果](unit21-host-crash-recovery.md)
- **K2 打开会话不重跑。** 冷读和打开原会话不重新执行工具，也不向模型发请求；已落盘结果保持原归属。[单元 21 已落盘结果](unit21-host-crash-recovery.md)
- **K3 卡片随日志恢复。** 新浏览器上下文和整页刷新后的工具卡与崩溃前相同：分步复用 ID 时每一步一张卡，各带自己的参数、状态和结果；被拒绝的批次不显示工具卡。[会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly) · [单元 31 I3](../agents/unit31-same-turn-calls.md)
- **K4 恢复后可以继续。** 同批重复声明使该轮以 `INVALID_RESPONSE` 结束，工具体不执行。新 Host 上同一会话以新的 `requestId` 发送的消息开启新轮，新轮可以合法复用刚被拒绝的调用 ID，并只执行一次。模型收到原来的用户消息，不收到被拒绝的声明和结果。原日志保持为前缀，每条用户消息保留自己的 `requestId`。[单元 31 I1](../agents/unit31-same-turn-calls.md) · [追加与派生](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/README.md#append-and-derive)

组件比较驱动两个真实 Host 进程、一个本地模型服务和 Chrome，在每个阶段读取日志、工具体执行记录和模型请求。K1–K4 都在这条轨迹中观察。原版在两个场景都违反规则：被拒绝批次的日志在重启后无法冷读（违反 K1，问题 [#1](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/1)），分步复用 ID 的两张卡合成一张（违反 K3，问题 [#4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4)）。
