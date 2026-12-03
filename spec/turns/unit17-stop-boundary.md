# 单元 17 · Web 停止执行的边界

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是活跃的普通 Web 会话。以 Host 收到真实 Web 的 `session/cancel` 并将本轮信号设为已取消为界，操作的取消原因应为 `user`。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1) · [停止入口](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L528)

- **S1 工具尚未启动。** 待批请求被撤回。已批准的请求保留原审批审计，尚未启动的工具仍不得运行。已经进入模型调用批次的未分派工具有成对的调用与结果记录，结果为 `ABORTED_BEFORE_DISPATCH`。之后抵达的原审批答复不得生效。[工具调用取消检查](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L191) · [工具批次与恢复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/README.md#failure-and-cancellation)
- **S2 前台 Bash 已启动。** 取消后应结束这次前台命令，等待进程退出后记录该调用的 `ABORTED`，以及这一轮中仍未分派的兄弟调用的 `ABORTED_BEFORE_DISPATCH`。已经写入的文件效果应保留。[前台 Bash 取消](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/shell/tool-bash/src/index.ts#L339) · [实际分派与取消排空](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L255)
- **S3 忽略迟到的模型输出，保留已交付文本。** Host 确认取消后，迟到的文本增量或工具块结束帧不能继续写入前端流、形成新的工具调用或恢复本轮。流式过程中已经显示的前缀应落入标为 `interrupted` 的消息，刷新后仍可见。[Agent 流处理与终态](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L490)
- **S4 轮次只结算一次。** 轮次关闭时持久化一个 `turn/end`，状态为 `aborted`，原因为 `user`，Web 显示 `Stopped`。需要排空的前台工具在其工具结果完成后才关闭轮次。[Agent 轮次结算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L408)

Lean 规格将正在停止、工具排空及已关闭分别建模。它检查已经保留的文本与写入，以及迟到事件无法触发新的应用动作。对进程的验收使用一个真实可取消的前台 Bash 子进程，后台任务和任意工具忽略取消信号的行为属于单独的规格。组件比较覆盖 S1、S2；五个 Chrome 用例的观察与模型预测比较，并由独立 judge 判定 S1–S4。
