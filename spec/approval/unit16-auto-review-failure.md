# 单元 16 · Auto review 技术失败与人工接续

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是普通 Web 会话启用实验性 Auto review 后，同一个轮次中的两个顺序 Native Bash 调用。用测试用的模型适配器控制审核的返回时机和结果，实际审批来自 Web 界面。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

- **F1 技术失败终止该调用。** 审核器报告超时、供应商错误或发出无效回复时，调用应得到 `AUTO_REVIEW_FAILED`，并保留原因供用户查看。它不能执行工具或转入人工待批。收到形似允许的文本后仍须等到审核流正常结束。[审核输出解析](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/src/index.ts#L614) · [失败结果](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/src/index.ts#L722)
- **F2 有效拒绝可由该调用的人工审批接续。** 当前审批策略是 `ask` 且后续守卫允许时，合法审核拒绝产生带原始原因的一次审批。它关联原工具调用 ID，批准后本体执行一次，拒绝后该调用以 `APPROVAL_REJECTED` 结束、无文件效果。Lean 也表达 `never` 策略下的终态拒绝。[Auto review 守卫](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/src/index.ts#L754) · [工具审批结果](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L451)
- **F3 下一个调用重新审核。** 前一调用失败、受人工批准或被拒绝时，同一轮的下一调用仍有自己匹配的审核请求。审核未完成时无实际执行，收到自己的允许后可执行一次。[逐调用审核](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/src/index.ts#L675)

Lean 模型把审核判定和人工答复应用到指定调用，证明技术失败终态、人工接续及调用之间的隔离。端到端测试核对两次审核的会话与参数、审批和工具事件、追加的文件行、主模型收到的工具结果，以及浏览器显示的失败原因。
