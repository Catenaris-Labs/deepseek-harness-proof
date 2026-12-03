# 单元 33 · 同轮复用 callId 时恢复尚未落盘的第二个结果

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。同一轮分两步调用同一工具，两次使用同一个调用 ID。第二次工具体已返回、结果尚未落盘时对 Host 发送 `SIGKILL`，新 Host 冷读原会话，Chrome 打开并刷新，再以原 `requestId` 接管会话，最后第三个 Host 冷读。[历史报告](../../docs/history/recovery/unit33-interrupted-step.md)

- **U1 已落盘的结果原样保留。** 冷读后第一步的结果及其来源调用不变；冷读本身不改动磁盘。[单元 21 已落盘结果](unit21-host-crash-recovery.md)
- **U2 未落盘的结果记为未知。** 第二步已有 `tool/call`、没有结果，冷恢复在日志末尾追加一条 `TOOL_OUTCOME_UNKNOWN` 结果，来源为第二步的 `tool/call`，随后结束该步并以 `interrupted` 结束该轮。[单元 21 结果未落盘](unit21-host-crash-recovery.md) · [共享恢复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/README.md#shared-recovery)
- **U3 恢复不重跑。** 冷读、打开、接管和再次重启都不重新执行工具，也不向模型发请求。[单元 21](unit21-host-crash-recovery.md)
- **U4 每步一张卡。** Chrome 首次打开和刷新后各显示两张卡：第一步为成功和原结果，第二步为错误并说明结果未知。[会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly) · [单元 31 I3](../agents/unit31-same-turn-calls.md)
- **U5 接管只确认修复。** 以原 `requestId` 再次提交被受理，只追加 `session/end-seed`，不启动新工作；修复后的日志在第三个 Host 冷读时原样读回，会话不活跃。[单元 21 已入队输入](unit21-host-crash-recovery.md)

组件比较驱动三个真实 Host 进程、一个本地模型服务和 Chrome，在每次崩溃、冷读、接管和刷新后读取日志、工具体执行记录和模型请求。U1–U5 都在这条轨迹中观察。原版把两步合成一张卡，违反 U4（问题 [#4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4)）。
