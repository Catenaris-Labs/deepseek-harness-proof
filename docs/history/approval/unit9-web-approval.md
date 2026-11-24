# 单元 9 · Web 审批并发与断线恢复

在上游 `2e39e70` 上，**7 个真实浏览器端到端用例在两次完整运行中均通过，未复现 #453 或 #5885 描述的症状**。测试使用 macOS 27.2、Chrome 157、上游构建的 Web 应用和原生工具执行器。模型输出由脚本固定，审批通过实际浏览器控件完成。

## 复查结果

| 场景 | 观察 |
|---|---|
| 同一条 assistant 消息发起两个真实 Bash 提权调用 | 此版本的 Bash 批次逐个发起审批。两张审批卡依次出现，批准各自写出对应标记，未出现点击批准后调用中止。[#453](https://github.com/deepseek-ai/deepseek-harness/discussions/453) |
| 两个请求真正同时挂起 | 同一轮的两个并行测试工具都在任何点击前写入 `approval/asked`。两张卡依次可答复；批准第一张时只写入对应文件。第二张分别覆盖批准和拒绝，后者不会写文件。 |
| WebSocket 在显示前或显示后断开 | 原生 Bash 和并行测试工具均跑了这两个时机。浏览器在不重新加载页面的情况下收到同一事件 ID 和调用 ID 的重放，审批卡出现，批准后工具执行并显示本轮最终回复。[#5885](https://github.com/deepseek-ai/deepseek-harness/discussions/5885) |

并行工具在真实工具本体中请求上游审批服务，它的副作用仅为写入测试工作区标记。原生 Bash 场景使用真实提权和真实 Bash 子进程。每个用例比较了审批卡的归属、Host 审批日志、首次答复前后及最终磁盘状态。断线测试通过 Playwright 关闭实际 WebSocket 两端，转发其余消息。

## Lean 规格

[Lean 模型](../../../lean/properties/approval/unit9-web-approval/Unit9/Proofs.lean)的 9 条定理涵盖审批决定按调用隔离、离线不能产生决定、重连保持待批状态、结算后不能重复答复、界面显示的审批必须待批且可操作，以及有效批准后的执行转移。浏览器测试将三个观察点交给 Lean 判定器。另用两条负对照确认判定器拒绝「有待批请求却没有可点的审批」和「首次批准导致另一调用执行」。[规格](../../../spec/approval/unit9-web-approval.md)

结论限于本版本的 macOS Web/Chrome、一个活跃会话和脚本化的请求顺序。原帖 #453 使用旧版 Windows。本次未覆盖 Windows、Electron 特有行为、多浏览器抢答、整页刷新、Host 重启或审批请求与 Host 取消的全部并发时序。

## 复现

按根目录 README 准备上游检出、Node 依赖和 Lean 4.36.0，然后从仓库根目录运行：

```sh
(cd upstream && pnpm run build:artifacts)
sh evidence/approval/unit9-web-approval/run.sh --reporter verbose
```

测试默认使用 Playwright Chromium；macOS 上已有 Chrome 时可直接使用该安装。可通过 `DSH_WEB_APPROVAL_CHROMIUM` 指定浏览器可执行文件。脚本会暂时把测试文件放入上游 Web 测试目录，并在结束时清理。
