# 单元 20 · Web 结果流重连

上游 `2e39e70`（`0.2.2-rc.5`）的 14 条 Lean 定理与 8 个真实 Chrome 端到端用例通过。每例都用两个从真实 Web 提交的会话检查内容归属，并把恢复后的 Follow 记录逐条对照 Host 持久化日志。界面的消息顺序、内容和工具调用 ID 全部一致，未观察到遗漏、重复、串会话或遗留的临时行。[规格](../../../spec/recovery/unit20-result-stream-recovery.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 内容 | WebSocket 断开并重连 | 整页刷新 | 切到 B，再切回 A |
|---|---|---|---|
| 活动回复 | 旧连接漏收的中间增量由新快照补回，同一尝试继续输出并显示一份完整回复。 | 新页面从活动快照重建同一个尝试，保留前缀，继续收到尾部。 | B 始终只显示 B 自己的回复与工具输出。A 在后台完成，切回后显示完整回复。 |
| 工具结果 | 第二条真实 Bash 结果已落盘，旧连接漏收该事件。新快照恢复原调用下的结果，Bash 无重跑。 | 刷新后从新快照取回同一条 `tool/result`，界面显示在原调用下。 | 第二条 Bash 结果在 B 已选中时产生。B 的结果未变化，切回 A 后两条结果各出现一次。 |

另外两例检查了活动回复恢复后的结算。重连后发生供应商失败时，持久化日志保留 `assistant/attempt` 审计，页面显示失败并停止显示临时文本。刷新后继续显示活动前缀，再点击停止时，页面仅保留已经显示的前缀，落盘为 `interrupted`，轮次记录用户取消。八例结算后都没有活动流式行。[浏览器用例](../../../evidence/recovery/unit20-result-stream-recovery/result-stream-recovery.e2e.ts)

断线和刷新用例截住真正的 `session/follow` 下行帧。回复用例比较被截住的尝试 ID 和增量位置；工具用例比较已持久化的原序号和事件内容。测试在恢复后的界面核对有序文本、工具卡和终态，并单独读取磁盘验证序号和完整事件。真实 Bash 在临时目录追加一次独立标记，以检查恢复没有重新执行工具。模型输出由本地适配器控制。

## Lean 与复现

Lean 证明下一合法事件只追加一次，跨会话和已覆盖事件不改变日志，遇到缺口不会越过缺失记录，连续赶上的尾部恢复后既无遗漏也无重复。它也描述了带活动前缀的新快照，以及失败、成功和取消怎样结束临时视图。八个用例将观察交给 Lean 判定器。判定器额外拒绝了消息遗漏、结果重复、序号缺口、串会话、结果挂错工具、遗留流式行和错误终态七个负对照。[Lean 模型](../../../lean/properties/recovery/unit20-result-stream-recovery/Unit20/Proofs.lean)

范围为同一个活跃 Web Host、两个普通会话的单轮历史及真实 Native Bash 结果。工具观察点是单条持久化 `tool/result` 的传输。长历史分页、后台 Job 自己的 `job/follow` 和 Host 重启属于独立范围。

按根目录说明准备上游检出、依赖和 Lean 后运行。

```sh
(cd upstream && pnpm run build:artifacts)
./unit20-result-stream-recovery/run.sh --reporter verbose
```

macOS 默认使用已安装的 Chrome，其他环境默认使用 Playwright Chromium。可通过 `DSH_RESULT_STREAM_RECOVERY_CHROMIUM` 指定浏览器。运行后清理临时工作区和暂存用例。
