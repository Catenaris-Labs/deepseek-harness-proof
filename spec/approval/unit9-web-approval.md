# 单元 9 · Web 审批并发与断线恢复

复查 [#453](https://github.com/deepseek-ai/deepseek-harness/discussions/453) 与 [#5885](https://github.com/deepseek-ai/deepseek-harness/discussions/5885)，目标为上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e` 的真实 Web 组合。

- **W1 审批可操作。** 已连接的页面进入稳定状态后，如果还有待批请求，至少有一个待批请求可以通过真实控件答复。界面可以逐个排队展示。界面展示的请求必须仍然待批且身份唯一。
- **W2 审批绑定。** 一个点击只决定它所对应的调用。两个请求都待批时，批准第一个应只让它执行；另一请求仍待批。拒绝不得产生写入。服务端询问和决定须通过审批 ID 配对；浏览器显示内容须能归属到同一个工具调用。
- **W3 连接恢复。** 同一个 Host 上仍待批的请求，在 WebSocket 断开并重建后应重新投递，保留原来的事件 ID 和调用 ID。恢复后用户可以继续答复；断线与重连均不会自动批准、重复询问或产生文件写入。
- **W4 批准后继续。** 在其余检查均通过且无外部取消的夹具条件下，批准的调用应实际写出正确标记；完成剩余审批后，同一轮应继续并显示最终回复。

来源：[审批身份与审计](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/approval.md)、[Remote 待批瀑布重放约定](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/remotes/README.md#known-limitations-and-deferred-work)。

Lean 判定器检查三个观察点，包括第一次答复前（若注入断线则在重连后）、第一次批准写入后及最终结算后。浏览器在每次真实操作前等待对应可见按钮，并用有界等待检查转移。断线时是否仍显示旧 DOM 不作为判定条件；规格要求离线点击在模型里不能形成有效决定，本轮没有在断开期间人为点击。
