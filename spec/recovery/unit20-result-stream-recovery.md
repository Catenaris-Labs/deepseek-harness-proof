# 单元 20 · Web 结果流重连

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是同一个活跃 Host 内的两个普通 Web 会话。在回复或工具结果正在交付时断开 WebSocket、刷新整页或切换当前会话。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

- **R1 恢复到连续的持久化记录。** 每个 `session/follow` 绑定一个会话，重开时采用该会话的快照与游标，再按顺序接收快照之后的事件。已覆盖的序号不得重复，已发现的缺口需要恢复，最终事件内容应与磁盘所读出的记录逐条一致。[会话日志与重连规则](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/README.md#use-this-package) · [Host Follow 开启路径](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/web/controller.ts#L36)
- **R2 恢复活动回复。** 活动尝试由快照单独重建。错过的增量要出现在重建后的前缀中，后续又到达的增量应拼接到同一个尝试。落盘后只显示一份回复，临时流式行应退场。[活动尝试与快照](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/types.ts#L493) · [客户端流式结算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/client/sessions/assistant-stream.ts)
- **R3 持久化工具结果保持原归属。** 如果工具执行完成且 `tool/result` 已持久化，浏览器漏收事件后通过快照拿回它。工具卡和输出归属原调用 ID，工具无需重跑。[工具结果传输](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/README.md#use-this-package)
- **R4 切换会话不改变结果归属。** A 在后台继续输出时，B 的对话只显示 B 的消息与工具结果。切回 A 后可见 A 自己完整、唯一的结果。[单会话 Follow 身份](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/web/controller.ts#L36)
- **R5 临时视图按终态结算。** 失败尝试保留审计，并从 Chat 撤下临时回复。用户取消保留已经交付的文本前缀并结束流式状态。成功结算用持久化回复替换临时视图。[失败与取消](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/README.md#failure-and-cancellation)

Lean 规格以一个选定会话、下一期望序号和独立的临时尝试表示客户端。用例分别比较实际 Follow、独立读取的持久化日志、真实 Bash 文件写入和界面中的消息、调用 ID、输出及终态。两个组件入口覆盖 R1、R2、R4、R5；八个 Web 用例的观察与模型预测比较，并由独立 judge 判定 R1–R5。

## 问题

- **Q20a**　成功结算的临时回复何时撤下？R5 只说成功结算用持久化回复替换临时视图，客户端 JSDoc 说临时行在所属 step 结束时退场。帧组件的 judge 只检查文档写明的撤下时机，不要求成功尝试在 step 结束时撤下；要求撤下的严格读法在两版 108 个序列上都不拒绝。
