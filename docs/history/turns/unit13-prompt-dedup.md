# 单元 13 · Web 任务提交去重

在上游 `2e39e70`（`0.2.2-rc.5`）的 macOS Web/Chrome 上，**同一会话的同一个 `requestId` 在三种时序里均只入队一次、产生一轮且实际执行一次**。不同 ID 的正对照和无效附件的负对照也通过。 [待验证规格](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 场景 | 真实结果 |
|---|---|
| 两个并发 HTTP 请求使用同一个 `requestId` | 两条请求都在服务端进入异步内容准备，放行前尚未入队。两条请求都返回 `accepted: true`，只有一条入队记录、一个用户消息和一次文件追加。 |
| 首次回执丢失，任务已领取、工具尚未开始时重试 | Host 已返回受理，浏览器实际收到网络失败。保留同一 `requestId` 重试返回已受理，最终只有一轮和一次文件追加。 |
| 首次回执丢失，任务完成且已落盘后重试 | 重试返回已受理，未新增入队、轮次或文件追加，界面仍只有一条最终回复。 |
| 两个并发请求使用不同 ID，文字相同 | 两条分别受理、执行，记录两轮和两次文件追加。 |
| 有效文本带无效附件收据 | 返回 `session/attachment-invalid`，零入队、零轮次、零文件追加。 |

首条请求从真实 Web 输入框发出。测试从该请求取得应用层 `requestId`，通过同一已认证的浏览器页面发送第二个 HTTP 请求，使用独立的传输层 `rpcId`。并发用例在内容准备入口设等待点，确认两条请求真正重叠，再调用原实现。回执丢失用例转发首条请求至真实 Host，确认 Host 返回成功后终止被浏览器拦截的响应，再显式重试。测试脚本提供模型输出，任务执行使用真实 Native Bash 在临时工作区追加一行。验收还把浏览器中的最终回复、Host 事件和从持久化存储读取的记录互相核对。 [受理实现](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L317)

## Lean 与复现

[Lean 模型](../../../lean/properties/turns/unit13-prompt-dedup/Unit13/Proofs.lean)的七条定理涵盖受理幂等、无效请求不入队、领取或执行后的重复受理、任意动作序列下入队与执行至多一次，以及不同请求身份之间的隔离。五个浏览器用例都把实际观察交给该模型的判定器。额外负对照确认判定器会拒绝重复入队、重复执行、两条并发请求没有重叠，以及完成结果没有显示。 [规格](../../../spec/turns/unit13-prompt-dedup.md)

结论限于本版本、活跃 Web Host、普通排队消息和脚本化模型响应。测试用显式请求重投来控制时序，浏览器自动重试策略及 Host 崩溃后的受理恢复属于独立范围。

按根目录 README 准备上游检出、依赖和 Lean 后运行：

```sh
(cd upstream && pnpm run build:artifacts)
sh evidence/turns/unit13-prompt-dedup/run.sh --reporter verbose
```

macOS 使用已安装的 Chrome，其余环境默认使用 Playwright Chromium。可通过 `DSH_PROMPT_DEDUP_CHROMIUM` 指定可执行文件。测试会清理暂存用例和临时工作区。
