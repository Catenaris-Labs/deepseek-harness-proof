# 单元 23 · Host 崩溃时仍有待批审批

**修复后，Host 为待批审批按原 ID 补记一次 `cancelled`。再次重启没有新增审批决定。** 两条真实 Chrome 用例都在 Bash 待批时强杀 `dsh web`，并以相同地址、端口和会话目录启动新进程。旧窗口发出的批准在崩溃前被截住，重启后从仍打开的旧浏览器上下文按原样发给新 Host。基线是上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e`（`0.2.2-rc.5`）。[规格](../../../spec/approval/unit23-approval-host-crash.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 重投旧批准的时机 | 实测结果 |
| --- | --- |
| 重启后尚无新审批 | Gateway 拒绝该请求，报告它引用的旧事件流已不存在。没有新的模型请求，旧 Bash 没有写入文件。新窗口显示原轮次中断，旧审批卡消失。 |
| 同一会话的新轮次已有另一条待批审批 | 旧批准仍被拒绝。新审批保持待批，日志和文件均无变化。点击新卡片的允许后，只记录一次 `allowed-once`，新 Bash 写入一次，新轮次正常完成。崩溃前在旧轮次已批准的另一条 Bash，其决定和一次写入原样保留。 |

原版在只读冷历史和可写恢复的 JSONL 中都缺少对应的 `approval/decided`。修复将已落盘但未结算的审批纳入共用日志补全路径，在轮次结束前合成决定。已有决定从待补集合移除，部分修复落盘后也可继续。轮次仍以 `interrupted` 结算，已登记的旧工具仍保留 `TOOL_OUTCOME_UNKNOWN`。再次 `SIGKILL` 后，第三个 Host 读取原有日志并重新打开可写会话。已有日志前缀完全一致，最多追加普通 `session/end-seed`，没有新增审批决定、模型请求或文件写入。[审批审计事件契约](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/interaction/user-approval/src/types.ts#L33) · [修复补丁](../../../evidence/approval/unit23-approval-host-crash/fix-pending-approvals.diff)

## Lean 与复现

14 条 Lean 定理覆盖待批审批的取消终态、旧答复隔离和新请求独立放行。新增的四条定理直接作用于审计日志，证明只追加原 ID 的取消决定、保留已有决定、保留其他 ID 的决定及再次恢复不追加同一个决定。修复后的两个真实用例均获 Lean 判定器接受，未修复的两个对照均检出原缺口。Session、fork、AgentLoop 恢复和审批服务的 140 个定向测试，以及[单元 21](../recovery/unit21-host-crash-recovery-fix.md)的五个真实 Host 回归均通过。

先按根目录说明准备上游依赖和 Lean。在干净的 `2e39e70` 检出上按顺序应用单元 21 和单元 23 的补丁，已经应用的补丁可跳过。

```sh
git -C upstream apply ../../../evidence/recovery/unit21-host-crash-recovery/fix-claimed-prompt.diff
git -C upstream apply fix-pending-approvals.diff
(cd upstream && pnpm run build:artifacts)
./unit23-approval-host-crash/run.sh --reporter verbose
```

默认要求两个用例均满足完整 Lean 规格。在已构建的未修复版本上可用 `DSH_UNIT23_EXPECT_APPROVAL_GAP=1` 确认两个用例仍能检出原来的缺口。可用 `DSH_UNIT23_UPSTREAM` 指定其他已构建的上游检出，用 `DSH_APPROVAL_HOST_CRASH_CHROMIUM` 指定浏览器。[测试代码](../../../evidence/approval/unit23-approval-host-crash/approval-host-crash.e2e.ts)

审批事件的持久化结构未变。在隔离检出重新生成持久化目录后，`verify-persistence-changes` 验证通过，结构变化为零。

范围为 macOS Web/Chrome、同一本地登录身份、已刷盘的 JSONL 和普通 Native Bash 提权审批。目标调用的首次批准被截在到达旧 Host 前。其他时序还包括目标调用已经获批但尚未分派时崩溃、不同登录身份及其他审批通道。补丁补全日志尾部仍处在打开轮次的审批，之前已被旧版写入 `turn/end` 的历史缺口不回填。
