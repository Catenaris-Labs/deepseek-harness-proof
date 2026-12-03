# 单元 18 · 模型流失败与重试

上游 `2e39e70`（`0.2.2-rc.5`）的 10 条 Lean 定理和 6 个真实 Chrome 端到端用例通过。失败、取消和截断的尝试中，完整或半截工具调用均未执行。六例都只录入一次原用户消息，两例成功重试也都没有重跑已完成的工具。[规格](../../../spec/turns/unit18-model-stream-retry.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 场景 | 实际结果 |
|---|---|
| 第一步断流，重试成功 | 两次模型请求都只有一份原用户输入，持久化只录入一次。失败尝试的两个工具块没有派发，重试成功后新工具写一行。 |
| 同一轮先执行工具，下一步断流并重试成功 | 重试请求只继承前一工具已结算的调用与结果。之前的写入保留一行，恢复后新工具追加一行，顺序正确。 |
| 重试一次仍断流 | 两次失败均写入尝试审计，只有一次重试启动。轮次以 `error` 结束并保留 `TRANSPORT`，只留下失败前已完成的写入。 |
| 已安排重试，等待期间点击停止 | 持久化记录有 `llm/retry`，没有 `llm/retry-started`。超过原定重试时间后无新供应商请求，轮次以 `aborted` 结束，原因为 `user`。 |
| 供应商流仍打开时点击停止 | 真实供应商连接被关闭，已交付的文本前缀以 `interrupted` 消息保留。当前尝试的完整和半截工具块都未进入分派。 |
| 供应商以 `max_tokens` 结算 | 两个工具块都没有派发。已输出文本保留，浏览器显示输出到达上限，轮次为 `max-tokens`。 |

测试从真实浏览器提交任务。仅监听回环的脚本化供应商发送 Messages SSE，生产 DeepSeek 适配器负责读取和解析。Host 已观察到一个完整工具块和另一个工具块的半截参数后，测试才主动断开连接或触发所需边界。验收核对真实模型请求中用户消息与工具历史的数量和身份、失败尝试的审计、工具调用与结果、真实 Native Bash 的文件副作用，以及浏览器显示的终态。[浏览器用例](../../../evidence/turns/unit18-model-stream-retry/model-stream-retry.e2e.ts)

## Lean 与复现

10 条定理涵盖未结算或失败的尝试无法派发、成功批次只能派发完整调用、重试保留已有录入和执行历史、输出截断不派发、停止清除待发重试，以及终态拒收迟到事件。六个真实 Web 用例把观察值交给 Lean 判定器。判定器也拒绝了六种人工篡改，包括失败尝试产生文件写入、重复执行已有工具、重复录入用户输入、失败工具进入后续历史、失败尝试被记录为已提交及错误终态。[Lean 模型](../../../lean/properties/turns/unit18-model-stream-retry/Unit18/Proofs.lean)

测试使用生产 Web Host、Messages 传输、重试与 Bash，供应商输出由本地服务控制。结论范围是同一活跃轮次的一次 `TRANSPORT` 自动重试预算及本次设定的停止、截断时序。恢复旧轮次的手动重试和其他供应商的自动重试策略属于独立验证范围。

按根目录说明准备上游检出、依赖和 Lean 后运行。

```sh
(cd upstream && pnpm run build:artifacts)
./unit18-model-stream-retry/run.sh --reporter verbose
```

macOS 默认使用已安装的 Chrome，其他环境默认使用 Playwright Chromium。可用 `DSH_MODEL_STREAM_RETRY_CHROMIUM` 指定浏览器。运行结束会清理临时工作区和暂存用例。
