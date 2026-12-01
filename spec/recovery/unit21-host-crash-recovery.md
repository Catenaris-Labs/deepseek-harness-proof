# 单元 21 · Host 崩溃与冷恢复规格

恢复以崩溃前已经落盘的会话日志为依据。一个已受理的输入在它对应的 `user/message` 落盘前仍是待处理工作，显式编辑、移除或取消等用户操作按各自的规格处理。未完成轮次可以终结为 `interrupted`，原请求仍须可处理。

| 崩溃时的持久状态 | 恢复要求 |
|---|---|
| 已入队，仍未领取 | 保留待办输入及原 `requestId` 和消息 ID。重试同一 `requestId` 只返回既有受理结果，原输入在后续处理时只产生一条用户消息。 |
| 已领取，尚无对应 `user/message` | 恢复待办输入及原身份。重启后同 ID 重试不重复入队，也不能让先前的受理记录掩盖待办输入丢失。 |
| 已有 `user/message` | 保留原事件，冷恢复和同 ID 重试都不会重新录入。 |
| 模型已提出工具调用，尚无 `tool/call` | 为原调用记录 `TOOL_NOT_STARTED`。 |
| `tool/call` 已落盘，结果尚未落盘 | 为原调用记录 `TOOL_OUTCOME_UNKNOWN` 并关联原 `tool/call`。工具有无外部副作用都得到同一分类。恢复不会自动重跑工具。 |
| `tool/result` 已落盘 | 保留原结果及归属，恢复不会新增这次调用的结果或重复产生副作用。 |
| 轮次尚未结束 | 补齐悬空工具结果，结束已启动的步骤，然后追加一个 `interrupted` 轮次终态。已完成的轮次保持原状。 |

恢复追加事件并保留已有日志前缀。对已完成冷恢复的同一份日志再次恢复，不重复追加事件。后续正常执行时，模型输入应包含保留下来的用户消息和原调用对应的工具结果，包括恢复生成的错误结果。

冷修复组件比较覆盖输入恢复和工具结果分类；五个崩溃截点的 Web Host 用例与模型预测比较，并由独立 judge 按上表判定。[Lean 模型](../../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean)把工具调用分为 `requested`、`recorded`、`result`，把输入分为 `queued`、`claimed`、`admitted`。`closeInterrupted` 定义轮次和工具结果修复，`restoreAdmission` 定义未完成输入领取的恢复。判定器将规格应用于五个实测崩溃窗口。复现步骤和实验范围见[验证报告](../../docs/history/recovery/unit21-host-crash-recovery.md)。

## 问题

- **Q21a**　已领取的输入所在步骤已经结束、却没有落盘对应的 `user/message` 时，冷恢复要不要恢复它？上表只说“已领取，尚无对应 `user/message`”时恢复。修复版在步骤已结束时不恢复。组件比较中的独立 judge 在这种情况下两种结果都接受。
