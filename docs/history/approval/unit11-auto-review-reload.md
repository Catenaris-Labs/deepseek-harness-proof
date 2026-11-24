# 单元 11 · 同一轮重载 Auto review

在上游 `2e39e70`（`0.2.2-rc.5`）的真实 Web 组合中，**Auto review 重载完成后的 10 次合法工具调用全部成功，未复现后续调用被错误取消。** 其中四次发生在同一轮重新选择 Auto 之后，每次都通过新实例的审核。插件包关闭期间另外两次合法调用在 Full access 下成功执行。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

| 重载入口 | 审核挂起时重载 | 两条工具调用之间重载 |
|---|---|---|
| 生产插件管理器关闭再开启插件包 | 旧审核收到插件卸载信号。晚到的允许结果对应 `ABORTED_BEFORE_DISPATCH`，没有写出文件。关闭期间和开启后的三条调用均成功。 | 第一条已审核的写入保留，关闭期间和开启后的三条调用均成功。 |
| 文件监听触发一次模块替换 | 同样只有旧审核对应的调用被取消。收到真实 `hmr/reload` 事件后，同一轮的三条调用均成功。 | 第一条已审核的写入保留。收到真实 `hmr/reload` 事件后，同一轮的三条调用均成功。 |

四轮均以 `completed` 结束。每个用例都核对了调用 ID、轮次、结构化错误码和真实文件内容。文件监听场景对上游插件的临时副本追加一行注释，通过实际文件监听器触发替换，并确认 Loader 换成新实例。

卸载时，活跃会话从 Auto 迁移到 **Full access**。浏览器测试直接验证了 `danger-full-access` 沙箱模式、`never` 人工审批策略，以及新调用在该模式下跳过 Auto reviewer。加载新实例后，现有会话仍保持 Full access，执行 `/permission auto` 后才重新逐次审核。这是目前上游文档规定的行为。 [上游 Auto review 规格](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/README.md)

原帖第二次出现取消时还记录了相邻工具被移除和 `sessionProjections` 上下文失效。本轮覆盖 macOS 27.2、Chrome 157、单会话的 Auto review 插件重载，主模型与 reviewer 使用脚本化响应。Windows Desktop 上工具注册变化并伴随投影服务失效的路径，以及真实模型供应商的时序，仍待复查。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

## Lean 与复现

[Lean 模型](../../../lean/properties/approval/unit11-auto-review-reload/Unit11/Proofs.lean)的九条定理覆盖迁移与重新选择、旧审核取消、保留已执行效果、Full access 下调用进展，以及新旧审核实例之间的隔离。真实浏览器的四组观测均通过 Lean 判定器。额外负对照验证该判定器会拒绝后续调用被误取消、旧审核晚到仍写入和重新选择 Auto 后跳过审核。 [规格](../../../spec/approval/unit11-auto-review-reload.md)

按根目录 README 准备上游检出、Node 依赖和 Lean 4.36.0，然后运行：

```sh
(cd upstream && pnpm run build:artifacts)
sh evidence/approval/unit11-auto-review-reload/run.sh --reporter verbose
```

macOS 有 Chrome 时使用该安装，其余环境默认使用 Playwright Chromium。可通过 `DSH_AUTO_RELOAD_CHROMIUM` 指定可执行文件。测试暂存文件、浏览器会话、配置和插件副本随运行结束清理。
