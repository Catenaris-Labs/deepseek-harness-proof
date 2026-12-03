# 单元 15 · 刷新、多窗口和迟到审批答复

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是同一个持续运行的 Host 和同一个已认证用户。模型区分审批请求、工具调用、承载请求的 Remote Event，以及浏览器建立的事件流。如 A 已结算而 B 仍在等待，A 的迟到答复不能结算 B。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

- **R1 重放待批请求。** 整页刷新或同一会话在第二个窗口打开时，仍有效的审批应可见且可答复。两个窗口收到各自的事件流身份，但事件 ID、会话和工具调用 ID 指向同一个请求。已结算请求从待批重放中撤下。[待批重放协议](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/remotes/README.md#known-limitations-and-deferred-work) · [Gateway 重放](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/gateway/src/index.ts#L522)
- **R2 首次有效答复结算。** 两个窗口都发出针对同一项的有效答复时，以第一条送达 Host 的有效答复为准。该审批 ID 只有一次决策审计。允许时该工具执行一次，拒绝时没有文件副作用。[Gateway 结算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/gateway/src/index.ts#L685)
- **R3 迟到答复和回执丢失。** 若审批已结算，其他来自活跃事件流的同事件答复是无操作。退役事件流中的答复也不能产生新决定，目前 Gateway 会拒绝这类重投。已发生的执行结果应保留，另一条仍待批的请求只接受自己的答复。[HTTP 回执入口](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/gateway/src/index.ts#L467) · [结算后的清理](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/gateway/src/index.ts#L685)

Lean 把浏览器流是否当前有效建模为窗口的连接代次，把每个请求的审批决策记在对应状态。真实浏览器测试另外核对 HTTP、Remote Event、持久化审批审计，以及原生 Bash 的实际文件行数。
