# 问题 9：崩溃后后台任务的登记永远没有结算记录

[验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**现象。** 后台任务开始时写 `job/registered`，结束时写 `job/settled`，两条记录之间是任务的整个运行期（`jobs-local` 的 `recordSessionEvent`）。上游类型注释说结算记录与登记按同一个 jobId 成对出现。如果 Host 在两者之间崩溃，冷恢复只补回合、步骤、工具结果、审批和已领取的消息，不处理任务记录，于是日志里留下一条永远不会结束的登记。重启后任务的实时状态已经随进程消失，日志却仍显示它已登记、未结算。[任务记录](../../upstream/packages/jobs/jobs-local/src/index.ts) · [任务事件类型](../../upstream/packages/jobs/jobs/src/types.ts) · [冷恢复](../../upstream/packages/core/session/src/repair.ts)

**为什么危害很小。** 这两种事件被标为仅用于日志（log-only），生产代码不从它们重建运行状态，所以界面和模型都不会看到一个卡住的任务。受影响的只有审计记录，性质与 #6 相同。

**证据。** 崩溃前缀扫描用两条基线各自的冷恢复打开 system-stop 停止调度中带后台任务那一组日志的每个记录前缀：修复版 11 次、原版 10 次冷启动停在登记之后、结算之前，打开后都没有结算记录。九个修复补丁都不涉及任务记录，所以两版行为相同。[前缀扫描](../../evidence/shared/crash-prefix-sweep.ts) · [Web Host 用例](../../evidence/shared/system-stop.e2e.ts) · [事件原子性](../../docs/EVENT-ATOMICITY.md)

**候选修复。** 冷恢复时为没有结算的登记补一条 `job/settled`，状态记为失败并注明进程中断。任务不属于某个回合，登记可能出现在更早的回合里，所以补记需要扫描整个日志，而不只是最后一个未结束的回合。未修改上游实现。

**复核意见。严重度低，未报告给上游。** 只影响审计记录，没有用户可见的后果；触发只需要任务运行期间进程崩溃。

---
