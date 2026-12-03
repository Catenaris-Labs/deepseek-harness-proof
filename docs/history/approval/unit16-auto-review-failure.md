# 单元 16 · Auto review 技术失败与人工接续

上游 `2e39e70`（`0.2.2-rc.5`）的 10 条 Lean 定理及 6 个真实 Chrome 用例通过。技术失败终止对应工具并显示失败原因。有效拒绝在 `ask` 策略下交给用户决定。每个用例中的第二个调用都在同一轮完成独立审核后才执行。[规格](../../../spec/approval/unit16-auto-review-failure.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 第一个调用的审核结果 | 实际观察 |
|---|---|
| 测试供应商的审核请求达到超时 | 返回 `AUTO_REVIEW_FAILED`，Web 工具详情显示 `TIMEOUT`，零人工审批、零文件写入。 |
| 已输出完整的允许文本，随后返回供应商错误 | 返回 `AUTO_REVIEW_FAILED`，界面显示 `SERVER` 错误。提前收到的允许文本没有导致人工审批或文件写入。 |
| 回复不是合法 JSON | 返回 `AUTO_REVIEW_FAILED` 并显示解析错误，零人工审批、零文件写入。 |
| 合法 JSON 给出协议禁止的 `high + allow` | 返回 `AUTO_REVIEW_FAILED` 并显示协议错误，零人工审批、零文件写入。 |
| 有效拒绝，用户点击 **Allow once** | 浏览器显示对应工具的审批和审核原因。批准前零写入，批准后记录 `allowed-once`，该工具写入一行。 |
| 有效拒绝，用户点击 **Deny** | 原审批记录 `rejected`，工具返回 `APPROVAL_REJECTED`，零文件写入。 |

用户从真实 Web 权限选择器启用 Auto review，再提交任务。模型适配器按两个步骤发出 Native Bash 调用，显式暂停两个审核流。第二个调用进入审核时，第一个调用已经结算，第二个标记文件仍不存在。允许第二个调用后，只有它向自己的文件追加一行，页面随后显示本轮完成回复。测试核对会话和待审核参数、调用 ID、人工审批 ID、持久化工具结果以及主模型收到的工具结果。[浏览器用例](../../../evidence/approval/unit16-auto-review-failure/auto-review-failure.e2e.ts)

## Lean 与复现

Lean 模型证明技术失败是终态，人工接续只能结算相应调用，有效拒绝在 `never` 策略下不会转人工，建模的任意动作序列对单条调用至多执行一次，并且前一调用失败后后一调用仍可审核和派发。所有浏览器用例都调用 Lean 判定器。另行篡改观察值，确认判定器拒绝技术失败后写入或转人工、错误分类、跳过后续审核、提前执行，以及审核通过后仍未执行。[Lean 模型](../../../lean/properties/approval/unit16-auto-review-failure/Unit16/Proofs.lean)

Chrome、Web Host、Auto review 插件、审批服务与 Native Bash 均使用原实现。模型和供应商行为由本地适配器控制。超时用例是在适配器内触发实际短时限，并验证软件收到供应商 `TIMEOUT` 后的完整处理；Auto review 当前没有独立于供应商的审核计时器。Web 测试覆盖 `ask` 策略下的普通 Native 调用，PTC、插件切换和长期不返回的供应商连接属于独立范围。

按根目录说明准备上游检出、依赖和 Lean 后运行。

```sh
(cd upstream && pnpm run build:artifacts)
./unit16-auto-review-failure/run.sh --reporter verbose
```

macOS 默认使用已安装的 Chrome，其他环境默认使用 Playwright Chromium。可通过 `DSH_AUTO_REVIEW_FAILURE_CHROMIUM` 指定浏览器。测试会清理暂存用例及临时文件。
