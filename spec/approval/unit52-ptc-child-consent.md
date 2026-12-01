# 单元 52 · PTC 父程序与子工具的独立审批

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是一次申请提权的 `run_code` 和它调用的一个同样申请提权的子工具。[历史报告](../../docs/history/approval/unit52-ptc-child-consent.md)

- **P1 子工具单独征求同意。** PTC 程序内的每个子调用都走完整的工具管线，包括它自己的审批；父程序获准不代表子工具获准。父程序被拒绝时程序不运行，也就没有子工具请求。[PTC 子调用](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/README.md#use-this-package)
- **P2 每个审批只决定一次。** 一次审批由第一个有效答复决定，审计中只有一条决定；之后的答复不改变它。[审批身份与结果](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/approval.md#identity-and-outcome)
- **P3 已结算审批的答复无效。** 对已经结算的审批再次答复，不产生新的决定，也不影响其他仍待批的审批。[Remote 结果的幂等](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/gateway/src/index.ts#L685)
- **P4 只有获准的子工具产生效果。** 子工具被拒绝时没有文件写入；获准时恰好写入一次。[工具执行](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/README.md#use-this-package)

组件比较在审批网关上按答复序列核对父、子两个审批，覆盖 P1–P3。P4 和真实审批面板由 Chrome 用例观察，与模型预测比较，并由独立 judge 判定 P1–P4。
