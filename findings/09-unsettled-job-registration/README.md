# 问题 9：崩溃后后台任务的登记永远没有结算记录

[Issue #9](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/9) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**现象。** 后台任务开始时写 `job/registered`，结束时写 `job/settled`，两条记录之间是任务的整个运行期（`jobs-local` 的 `recordSessionEvent`）。上游类型注释说结算记录与登记按同一个 jobId 成对出现。如果 Host 在两者之间崩溃，冷恢复只补回合、步骤、工具结果、审批和已领取的消息，不处理任务记录，于是日志里留下一条永远不会结束的登记。重启后任务的实时状态已经随进程消失，日志却仍显示它已登记、未结算。[任务记录](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/jobs/jobs-local/src/index.ts) · [任务事件类型](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/jobs/jobs/src/types.ts) · [冷恢复](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/session/src/repair.ts)

**为什么危害很小。** 这两种事件被标为仅用于日志（log-only），生产代码不从它们重建运行状态，所以界面和模型都不会看到一个卡住的任务。受影响的只有审计记录，性质与 #6 相同。

**证据。** 原版前缀扫描有 10 次冷打开留下孤立登记。修复版在 187 份日志的 3,611 个记录前缀上做了 9,180 次冷打开（含部分补记），未出现孤立登记。单元 38 在生产者运行、正常完成、被终止以及大输出完成四种情况下分别杀掉 Host，检查只读历史、可写恢复和第二次重启。只有运行中的登记补记中断；已存的生产者结果保持原值。任务没有重跑，也没有补发完成通知。[双基线回归](../../evidence/recovery/unit38-job-host-crash/job-crash.e2e.ts) · [前缀扫描](../../evidence/shared/crash-prefix-sweep.ts)

**可写恢复怎样读取登记。** 同时装载 `sessions` 与 `sessionProjections` 时，jobs-local 注册仅供 Host 使用的 `localJobAudit` 投影（状态版本 1）。投影按登记顺序保留本会话尚未结算的任务。fork 继承的登记属于父会话，按 owner 过滤后，与原先扫描 `ownEvents()` 得到的集合相同。恢复仍会查询实时注册表，再为每个缺失任务补记；成功追加的结算一起 flush。投影折叠及检查点重放本身只计算状态。`./check.sh` 的前缀扫描固定审计时钟，在每次冷修复（3,611 个真实前缀及其部分补记，共 21,971 次）时都用迁移前的历史扫描逐字段核对新投影给出的结算及顺序，结果全部相同，其中 13 次确有待补的结算。[等价核对](../../evidence/shared/crash-prefix-sweep.ts)新增测试覆盖子会话复用父 job ID，以及可用、缺失和版本不兼容三种检查点。

**同进程恢复对照。** `./check.sh` 在修复版的 `jobs-local` 测试中启动一个真实登记、由测试控制完成时间的任务，再触发其所属会话的 `resume`。恢复回调返回时，原 job ID 仍为 `running`，日志中有登记且结算数为 0。生产者正常完成后，同一 owner 和 job ID 恰有一条结算，内容为 `completed / producer / producerReported: true`。[永久回归](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/jobs/jobs-local/tests/jobs.spec.ts) · [检查入口](../../evidence/shared/check-recorded-cases.py)

**基线补丁。** `jobs-local` 在取得写权后的 `agent/created`（`source === 'resume'`）读取覆盖该会话历史的审计投影，其中也保留已结束回合的未结算登记。它按原 job ID 补写并 flush，跳过已有结算、其他 owner 和本进程注册表里仍保留的任务。只读查询只展示实际记录；它无法判断另一个持有写权的进程是否仍在运行任务。Lean 的 `cold_open_settles_all` 和 `second_open_adds_no_settlements` 分别证明空注册表下任意有限的本会话审计历史都能配平、重复打开不产生新结算。[补丁](../../evidence/recovery/unit38-job-host-crash/fix-interrupted-job-audit.diff) · [独立补丁](../../evidence/recovery/unit38-job-host-crash/fix-interrupted-job-audit-standalone.diff) · [定理](../../lean/model/Model/Proofs/JobAudit.lean)

**补记失败。** 实测 Cordis 的普通 `emit` 会忽略监听器返回的 Promise，监听器拒绝可触发 `unhandledRejection`。可写恢复实际使用 `await ctx.serial`，修复前注入 append 异常或 flush 拒绝都会让 `agents.announce` 拒绝；AgentLoop 会回滚这次创建。修复后 append 失败只警告该会话和 job ID，继续补其他任务；flush 失败只警告该会话及本批成功追加的 job ID。两种情况下后续创建监听器都正常运行。再次从含结算记录的日志恢复时不会重复补记；若 flush 失败后进程退出，真正落盘的前缀决定下次还有哪些登记需要补记。[Cordis 分派](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/vendor/cordis/src/events.ts) · [创建与回滚](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/src/index.ts) · [故障注入回归](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/jobs/jobs-local/tests/jobs.spec.ts)

**兼容性。** 仅持久化的 `job/settled` 新增原因 `interrupted`，配合 `status: failed` 和 `producerReported: false` 表示 Host 已中断、生产者结果未知。实时接口中的 `teardown` 仍指 registry 实际调用了取消。旧读者可保留此审计记录；不据此重建任务。补丁含第 4 版格式的变更确认、schema 及双语文档。

**复核意见。严重度低，未报告给上游。** 只影响审计记录，没有用户可见的后果；触发只需要任务运行期间进程崩溃。

---

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 38 [`j3_original_fails`](../../lean/properties/recovery/unit38-job-host-crash/Unit38/Spec.lean#L42)。
