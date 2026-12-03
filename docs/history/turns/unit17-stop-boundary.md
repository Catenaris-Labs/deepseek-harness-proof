# 单元 17 · Web 停止执行的边界

在上游 `2e39e70`（`0.2.2-rc.5`），10 条 Lean 定理和 5 个真实 Chrome 端到端用例通过。每例都由浏览器的 **Stop generating** 按钮触发，Host 在本轮写入一次 `turn/end`，状态为 `aborted`，原因为 `user`。先前的文件写入和已显示文本均保留，重载后仍能看到文本和 `Stopped` 状态。[规格](../../../spec/turns/unit17-stop-boundary.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 停止时机 | 实际观察 |
|---|---|
| 浏览器已点批准，回执请求尚未发到 Host | 请求被撤回，原审批 ID 只记录一次 `cancelled`。随后送达原批准请求未放行工具，目标和后续调用均返回 `ABORTED_BEFORE_DISPATCH`。 |
| 审批已通过，工具本体尚未运行 | 原审批 ID 保留 `allowed-once`。停止后送达重复答复并释放分派等待点，目标与后续调用均返回 `ABORTED_BEFORE_DISPATCH`，无新增写入。 |
| 前台 Bash 已启动并追加一行 | 确认命令 PID 当时存在。停止后 PID 消失，原来的一行保留，后半段和后续工具都无写入。已启动调用返回 `ABORTED`，等待中的后续调用返回 `ABORTED_BEFORE_DISPATCH`。 |
| 模型正在输出，后续文本增量迟到 | 流适配器在确认 Host 已取消后才产出下一个文本增量。浏览器、Host 可见流和持久化消息均无迟到文本。已经显示的前缀作为 `interrupted` 消息保留。 |
| 模型的迟到输出正好补齐工具调用 | Host 取消后收到该工具块的结束帧，未提交该工具块、产生调用记录或执行文件写入。已经显示的前缀作为 `interrupted` 消息保留。 |

所有用例使用真实 Chrome、Web Host、审批服务、会话持久化及 Native Bash。用于测试的 `tools/pre-execute` 监听器让目标工具走真实审批管线，以便准确覆盖批准后、工具本体开始前的窗口。分派前用 `tools/execute` 等待点暂停真正的工具实现。运行中用 Bash 写入的 PID 和标记文件定位时序。模型流来自本地测试适配器。测试交叉核对浏览器、取消回执、审批 ID、进程、文件、实际模型输出及从磁盘读回的会话日志。[浏览器用例](../../../evidence/turns/unit17-stop-boundary/stop-boundary.e2e.ts)

## Lean 与复现

模型证明停止保留已有文本和写入、撤回待批审批并保留已经结算的批准。停止后无法通过迟到审批、模型输出或分派事件回到运行状态。已启动的工具必须先排空，关闭是终态，重复关闭无法增加终态记录。五个场景都把真实观测交给 Lean 判定器。判定器还拒绝了重复审批、进程仍在运行、原有写入丢失、后续调用写入、迟到文本落盘、刷新后前缀丢失以及重复终态这七种人工篡改。[Lean 模型](../../../lean/properties/turns/unit17-stop-boundary/Unit17/Proofs.lean)

范围限于 macOS Chrome 上的活跃 Web Host 和前台 Bash。已经脱离当前轮次的后台任务、忽略取消信号的外部工具、Host 崩溃恢复需要不同的验证。

按根目录说明准备上游检出、依赖和 Lean 后运行。

```sh
(cd upstream && pnpm run build:artifacts)
./unit17-stop-boundary/run.sh --reporter verbose
```

macOS 默认使用已安装的 Chrome，其他环境默认使用 Playwright Chromium。可通过 `DSH_STOP_BOUNDARY_CHROMIUM` 指定浏览器。测试会清理暂存用例和临时工作区。
