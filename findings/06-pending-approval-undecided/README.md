# 问题 6：崩溃时待批的审批，日志里永远缺「决定」

[Issue #6](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/6) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**通俗地说。** 请假单递上去，领导还没批，公司就停电了。来电后这张单子作废了，不会被批准，也不会被执行，这是对的。但档案里只有「已提交」，永远没有「已批准」「已驳回」或「已作废」，查账的人会觉得流程没走完。

**现象。** 工具在等用户审批时 Host 崩溃。重启后，旧的批准答复被正确拒绝，工具也没执行；但日志里那条 `approval/asked` 再也没有配对的 `approval/decided`。

**违反的文档。** 事件定义写着每个 `approval/asked` 后面「总会」跟一条 `approval/decided`，「每个请求恰好一条」。[persistence-catalog.md 中的 approval/decided](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/persistence-catalog.md#approvaldecided--log-only)

**原因。** 崩溃恢复只补工具结果和轮次结束标记，不处理审批。[repair.ts#L53](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/repair.ts#L53)

**为什么严重度低。** 只是审计记录不完整。安全行为是对的：旧批准不能放行任何调用。

**修复。** 恢复时为没有配对的 `approval/asked` 按原 ID 补一条 `approval/decided: cancelled`；已有的决定不动，重复恢复不会重复补。[fix-pending-approvals-standalone.diff](../../evidence/approval/unit23-approval-host-crash/fix-pending-approvals-standalone.diff)（这份补丁可直接用于原版；仓库里另一份 `fix-pending-approvals.diff` 依赖 #2 的补丁）。Chrome 2/2，Session 恢复测试 33/33。

```sh
DSH_UNIT23_EXPECT_APPROVAL_GAP=1 ./evidence/approval/unit23-approval-host-crash/run.sh --reporter verbose   # 修复前
./evidence/approval/unit23-approval-host-crash/run.sh --reporter verbose                                    # 修复后
```

**复核意见：确认，严重度低。**

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 23 [`a1_original_fails`](../../lean/properties/approval/unit23-approval-host-crash/Unit23/Spec.lean#L25)。
