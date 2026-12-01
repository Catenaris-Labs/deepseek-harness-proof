# 单元 40 · 后台输出断线续读

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是 Web 通过 `job/follow` 断线后从字节游标续读后台任务的输出。[历史报告](../../docs/history/recovery/unit40-job-follow.md)

- **J1 输出环有界。** 每个任务有一个有界的输出环，保留的字节不超过容量，较早的输出被淘汰。[输出环](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/jobs.md#the-output-ring)
- **J2 从游标续读。** 观察者从绝对字节位置读取保留的输出，不移动模型的游标。读取结果的下一游标是已读到的流末尾。[输出环](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/jobs.md#the-output-ring)
- **J3 缺失如实报告。** 游标早于最早保留的字节时，读取标记为有缺失；没有缺失时，返回的就是从游标起的全部输出。[输出环](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/jobs.md#the-output-ring)
- **J4 断线续读不重复。** Web 重连后从上一代的游标续读，不重复交付已收到的输出，终态只交付一次。[Job Web 观察](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/job-controller/README.md#use-this-package)

组件比较对生产 `OutputRing` 覆盖 J1–J3。J4 和真实 WebSocket 由 Web 用例观察，与模型预测比较，并由独立 judge 判定 J1–J4。
