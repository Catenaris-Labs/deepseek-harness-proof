# 单元 19 · 并行工具与后台任务的结果归属

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围为活跃 Web 会话中同一 Native 批次或同一个 Node `run_code` 程序的工具调用，以及由该会话持有的进程内 Job。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

- **P1 Native 结果保持模型顺序和调用身份。** 当多个可并行调用同时在途时，任一个较晚的结果可以先完成，持久化和后续模型输入仍按模型给出的顺序提交。每条结果使用发起调用的 `callId`，成功值和错误保持原归属。[Native 批次提交](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/batch.ts#L117)
- **P2 PTC 结果保持提交顺序和调用身份。** Node 程序中的并行工具子调用拥有各自的 `subCallId`，附着于原 `run_code`。落盘按提交顺序，结果正确返回相应的 Promise。模型收到外层 `run_code` 的结果；子调用审计作为日志供界面使用。[PTC 调度和提交](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/src/ptc.ts#L334) · [子调用事件](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/src/types.ts#L20)
- **J1 接收任务与任务终态分别记录。** 启动工具成功只说明后台任务已接收。Job ID 贯穿启动结果、所属会话日志、模型读取、Web 观察与取消。PTC Job 保留创建它的子调用和外层调用身份。正常退出是 `completed`；命令非零退出仍是 `completed`，另带退出码；生产者终态失败为 `failed`，用户取消为 `killed`。[Job 状态与审计](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/jobs.md#session-lifecycle-records) · [Bash 状态映射](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/shell/tool-bash/src/background.ts#L38)
- **J2 输出由 Job ID 和各自游标限定。** Web 观察读相应 Job 的保留输出且不消耗模型游标。模型首次读取未消费的输出，后续读取只得到新增输出。另一 Job 的输出和游标不受影响。[Job Web 观察](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/job-controller/README.md#use-this-package) · [`job_output` 的模型读取](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/jobs/tool-jobs/src/index.ts#L509)

Lean 用按 ID 写入的结果槽表示并行批次，用每个 Job 独立的状态、输出列表和模型游标表示 Job 读取。真实测试用持久化调用身份、调用方实际收到的值、Chrome 的输出流和原生 Bash 的输出复核。组件比较覆盖 J1、J2；并行读取的两个 Web 用例与模型预测比较，并由独立 judge 判定 P1、P2。
