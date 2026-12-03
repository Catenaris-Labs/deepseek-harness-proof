# 单元 38 · 后台 Job 跨 Host 崩溃

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。模型发起一个进程内后台 Job，读取首段输出后停止该轮；随后 Job 继续运行、正常完成或被用户 `job/kill`，再强杀 Host 并用同一数据目录启动两次。[历史报告](../../docs/history/recovery/unit38-job-host-crash.md) · [问题 #9](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/9)

- **J1 停轮不停 Job。** 停止发起任务的轮次不结束后台 Job；Job 仍为 running，之后的输出仍可实时跟读。[Job 生命周期](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/jobs/jobs-local/README.md#lifecycle)
- **J2 落盘记录保留原身份。** 注册记录保留原 Job ID、owner 和创建调用；结算记录沿用注册的字段，结束时间不早于开始时间，原因分别为生产者完成或显式 `job/kill`。读过的输出留在 `job_output` 结果中，正常结算的尾段在完成通知中，超出内联上限的尾段不写入通知。[会话时间记录](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/jobs/jobs-local/README.md#session-timing-records)
- **J3 崩溃中断的 Job 得到结算。** 崩溃时只有注册、没有结算的 Job，在会话被接管时追加一条 `interrupted` 结算，状态为 failed、不由生产者报告；再次重启不重复追加。[会话时间记录](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/jobs/jobs-local/README.md#session-timing-records) · [问题 #9](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/9)
- **J4 重启后没有实时 Job。** 新 Host 不恢复实时注册表和输出缓冲区：`job/list` 为空，`job/follow` 和 `job/kill` 报原 ID 不存在。冷读保留旧日志前缀，生产者不重跑，模型不收到新请求。[可能出错的地方](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/jobs/jobs-local/README.md#what-can-go-wrong)

组件比较驱动三个真实 Host 进程、一个本地模型服务和 WebSocket 跟读，在每个阶段读取会话日志、生产者执行记录和实时接口。J1–J4 都在这条轨迹中观察。原版不为崩溃中断的 Job 追加结算，在 Job 仍运行的用例中违反 J3（问题 #9）。
