# 单元 13 · Web 任务提交去重

目标为上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是活跃 Web 会话中通过 `session/prompt` 提交普通排队任务。身份由会话与应用层 `requestId` 决定。每次 HTTP 请求另有传输层 `rpcId`。 [第三版待验证规格](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

- **D1 并发受理。** 同一会话、同一 `requestId` 的两条请求即使都进入异步内容准备，也只允许一次入队。两条有效请求返回相同的受理结果，最终只有一次领取和执行。 [提交协议](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/README.md#use-this-package)
- **D2 受理回执丢失。** Host 已受理但浏览器没收到 HTTP 回执时，使用原 `requestId` 重试应得到已受理的回复。去重历史在任务被领取、执行完毕或从队列移除后仍有效。浏览器测试分别观察领取后暂停派发，以及任务完成且已落盘后的重试。 [入队记录与受理恢复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L389)
- **D3 身份隔离。** 不同 `requestId` 的合法任务按各自身份入队。内容文字完全相同也可以各执行一次。Lean 模型还区分会话身份，浏览器测试覆盖同一会话中两条不同身份的请求。
- **D4 提交完整性。** 文本和附件组成一次受理。整组内容通过校验才可入队；带无效附件的提交应明确拒绝，文本部分不得单独入队或执行。 [附件受理规则](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/README.md#use-this-package)

本单元通过 Host 的入队事件、持久化用户消息、轮次与工具结果，以及 Bash 追加的文件行数分别验收。这些用例使用受支持的 API 请求结构，排除 Host 重启、跨会话浏览器提交、已移除待办在 UI 中的重试及其他队列模式。模型仍可表达任意次重投递和从队列移除后的重试。

## 问题

- **Q13a**　同一 `requestId` 已经受理后，再用无效附件提交，应拒绝（D4）还是按原受理结果回复（D2）？文档没有区分这两条的先后。实现按原受理结果回复，且不再入队。独立 judge 的主读法两种回复都接受，只要求不入队；D4 优先的严格读法在两版各拒绝 204 个序列中的 20 个，都属于这种情况。
