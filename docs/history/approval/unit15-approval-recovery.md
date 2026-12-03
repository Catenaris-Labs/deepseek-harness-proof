# 单元 15 · 刷新、多窗口和迟到审批答复

上游 `2e39e70`（`0.2.2-rc.5`）的四个真实 Chrome 用例覆盖整页刷新、两个窗口抢答的两种顺序，以及批准回执丢失后重投。每个用例在一个活跃的 Web Host 内完成，审批只结算一次，迟到答复均未影响后一项审批。[规格](../../../spec/approval/unit15-approval-recovery.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 场景 | 实际结果 |
|---|---|
| 第一项审批正待答复时整页刷新 | 新事件流收到同一会话、事件 ID 和工具调用 ID。浏览器重新显示待批卡，批准后 Bash 写入一行。 |
| 两窗口对同一审批发出相反答复，批准先到 | 两条请求都从真实按钮发出，放行前均停在浏览器拦截处。Host 先记录一次批准，Bash 写一行。拒绝随后到达并收到成功回执，审批和文件都无新变化。 |
| 两窗口对同一审批发出相反答复，拒绝先到 | Host 先记录一次拒绝，Bash 未写文件。迟到的批准收到成功回执，目标工具仍未执行。 |
| 批准已提交，浏览器收到网络失败 | Host 的真实成功回执被拦下，浏览器重新连接。精确重投旧事件流的答复时，Gateway 返回 `gateway/internal`，原因是旧事件流已失效。第一项仍只有一次审计、一次写入。刷新后仅第二项待批卡出现。 |

两个抢答场景都在第二项已出现时才放行迟到答复。第二项的审批状态和文件在此时保持未结算，点击它自己的批准按钮后才写入一行。测试核对了两项各自的审批 ID、工具调用 ID、持久化审批事件及工具结果，双方最终都看到同一个完成回复。[浏览器用例](../../../evidence/approval/unit15-approval-recovery/approval-recovery.e2e.ts)

## Lean 与复现

10 条定理涵盖刷新保留审批、重放条件、退役事件流失效、审批身份隔离、首个答复胜出、重复答复无效、任意答复序列至多结算一次，以及拒绝后不允许执行。四个浏览器用例把网络、审计和文件效果的观察交给 Lean 判定器。判定器还拒绝了第二窗口没有显示、重复结算、迟到答复串单、拒绝后仍写入，以及重放已结算请求五种人工篡改。Web、Host、审批服务和 Bash 执行使用真实实现，模型输出来自本地重放，无需供应商账号。[Lean 模型](../../../lean/properties/approval/unit15-approval-recovery/Unit15/Proofs.lean)

范围包括同一 macOS Host 上 Chrome 的两个独立浏览器上下文。回执丢失测试用截断真实 HTTP 回执和显式重投来控制顺序。Host 重启、跨登录身份、其他 Web 引擎和自动重投策略属于独立范围。

按根目录说明准备上游检出、依赖和 Lean 后运行。

```sh
(cd upstream && pnpm run build:artifacts)
./unit15-approval-recovery/run.sh --reporter verbose
```

macOS 默认使用已安装的 Chrome，其他环境默认使用 Playwright Chromium。可通过 `DSH_APPROVAL_RECOVERY_CHROMIUM` 指定浏览器。测试会清理暂存用例和临时工作区。
