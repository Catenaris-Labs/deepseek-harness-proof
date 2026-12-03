# 单元 6 · 沙箱不可用时拒绝执行

被测版本为 DeepSeek Harness `2e39e70496aa02986ca6a820c5d497e816b69d7e`。这是[第二版跟踪 issue](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)的第二项。

- **S1 失败时拒绝执行。** 有效模式为 `read-only` 或 `workspace-write` 时，如果沙箱准备失败、runner 无法启动，或 runner 在执行工具命令前拒绝其配置，Bash 执行器不能改为直接启动原命令。
- **S2 对外报告故障。** 前台失败返回 `SANDBOX_UNAVAILABLE`。后台调用可以先返回 job ID；准备失败应体现在 job 终态，runner 启动或初始化失败应体现在终态详情里。
- **S3 观测正对照。** 在明确配置为 `danger-full-access` 时，同一个测试命令能写下标记，证明其路径可写、命令本身有效，且前后台观测能检测到真实执行。

Lean 模型把提供方成功返回包装参数记为 `prepared`，将真正启动 runner 与发出其启动请求分别记录。进入终态后忽略迟到事件。集成测试以逐参数比较核对包装结果，并用命令的标记文件验证执行效果。

规格来源：[Bash 沙箱的故障与恢复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/shell/bash-sandbox/README.md#failures-and-recovery)和[进程沙箱的模式与强制执行](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/sandbox.md#mode-and-enforcement)。
