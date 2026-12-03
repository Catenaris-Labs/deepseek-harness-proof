# 验证总结 · 内部记录

对象：DeepSeek Harness，提交 `2e39e70496aa02986ca6a820c5d497e816b69d7e`（`0.2.2-rc.5`）。原版源码引用固定在该提交，修复链接指向 fork 或本仓库的补丁。修复版由 [upstream 子模块](upstream) 锁定，每处修复的问题对应一个提交，共十个。

本文分三部分。第一部分说明 Lean 证明了什么，以及这些证明通过哪些证据接到真实实现上。第二部分列出我们写下的规格中，在真实实现上不成立的 10 处，也就是本项目发现的实现问题。第三部分说明修复有没有引入新问题：每个修复只在它的触发条件上改变行为。这些结论都没有报告给上游。

阅读时请注意一个区别：Lean 定理证明的是模型的性质。模型和 TypeScript 实现之间没有等价性证明，两者的对应靠真实录制、内核证书和组件差分在有限输入上确立。第二部分的每一处，都是在真实实现上观察到违反规格的运行。

A 档在两份固定源码上分别核对规则读法，用 trace 固定规则和代码出处，用独立 judge 检查真实输出。Q1 和无快照调用保留为文档没说清的地方。#5 的 170 个原版反例中，有 39 个即使允许三个 waterfall 改写也不满足守卫契约。同一组 25 个手写注入错误，模型检出 22 个，独立 judge 检出 21 个，同时使用检出 22 个。正向修复与 side 的重复补丁另列。十个实现问题的计数不变。[方法和范围](README.zh-CN.md#22-方法) · [变异对照](docs/SMH-MUTATIONS.md)

---

## 一、Lean 证明了什么

### 规模

54 个 Lean 工程共 6,098 个定理常量，只依赖 Lean 的三个标准公理，没有 `sorry`。其中单元中手写的模型定理 733 条、规则定理 377 条，共享模型 171 条。173 条状态机精化和 33 条函数精化全部证完；函数精化都经过检查，没有一条两边按定义直接相等。[公理与身份检查](evidence/shared/check-lean-models.py) · [覆盖清单](docs/LEAN-MODEL-COVERAGE.md)

### 规则即定理

按 smh 的严格做法，每个单元的模型照原版 `2e39e70` 建，连同其中的 bug；修复版 `254a15c` 是模型的 `fixed` 变体。两版上模型与真实输出的差异都是 0。规格中的每条规则在 `UnitN/Spec.lean` 里写成定理，52 个单元共 377 条。在两版上都成立的规则直接证明；原版违反的规则，在原版模型上证伪（26 条定理，分布在 15 个单元：23 条直接是 `¬ 规则`，另 3 条证明反例运行的结果，即单元 14 的 `q4_torn_original`、单元 17 的 `window_original_fails` 和单元 32 的 `k1_original_fails`），反例就是真实代码上复现的那次运行，同一条规则另在 `fixed` 变体上证明成立。第二部分的十个问题，就是这些被证否的规则。每条定理都由该单元的 trace 接到规则原文，只依赖三个标准公理。

| 问题 | 原版上证否的规则定理 |
| --- | --- |
| #1 | 单元 31 `i1_original_fails` `i2_original_fails`；单元 32 `k1_original_fails` `k4_original_fails` |
| #2 | 单元 21 `r2_original_fails` `targets_original_fails` |
| #3 | 单元 34 `f3_original_fails` `f3_fork_original_fails`；单元 35 `c1_original_fails`；单元 36 `n3_original_fails` |
| #4 | 单元 30 `w4_original_fails`；单元 31 `i3_original_fails`；单元 32 `k3_original_fails`；单元 33 `u4_original_fails`；单元 35 `c2_original_fails`；单元 36 `n4_original_fails` |
| #5 | 单元 4 `a1_original_fails` `a2_original_fails` `a4_original_fails` `fields_original_fails` |
| #6 | 单元 23 `a1_original_fails` |
| #7 | 单元 24 `s3_route_original_fails`；单元 25 `v1_original_fails` |
| #8 | 单元 14 `q4_torn_original`（撕裂前缀丢失消息的反例运行） |
| #9 | 单元 38 `j3_original_fails` |
| #10 | 单元 17 `window_original_fails`（窗口内停止丢失消息的反例运行） |

### 证明怎样接到实现上

- **模型分层连通。** 多会话日志 → 单会话 → 服务层 → 进程 I/O，各层之间都有投影或精化。173 条状态机精化中，61 条以任意会话事件为输入；58 条只接受指定事件的，各有任意 Host 事件重放定理；50 条组件精化，各有“替换后整个 Host 状态相等”的定理。覆盖检查强制要求这些配套定理。
- **真实录制。** 原版和修复版各一遍，每边 2,909 条序列、16,785 个检查点，全部与对应版本的模型语义一致。
- **内核证书。** 单元 1、4、5、7、8、21、23、25、31 在各自整个有限输入域上，把真实输出写成 Lean 函数，由内核逐项证明等于模型语义；有问题的单元对两个版本各出一份。
- **组件差分与崩溃前缀扫描。** Lean 与 TypeScript 的组件差分全部一致。崩溃前缀扫描用两个版本各自的冷恢复，打开原版 186 份、修复版 187 份真实 Host 日志的每个记录前缀。

### 按主题

| 主题 | 证明的性质（模型中对任意输入成立） | 关键定理 | 与实现的对照 |
| --- | --- | --- | --- |
| 工具调用关卡 | 拒绝和取消不可推翻；守卫只会收紧，顺序无关；ask 必须得到批准；未知工具不会运行 | `deny_is_final`、`cancel_is_final`、`guards_only_narrow`、`guard_order_irrelevant`、`ask_needs_grant`、`unknown_never_runs`（[单元 1](lean/properties/gate/unit1-gate/Unit1/Proofs.lean)） | 21,000 个输入的内核证书 |
| 可见性 | 自己注册的工具优先；限制只会收窄且顺序无关；步骤快照只放行快照时可见的定义 | `own_wins`、`restrict_narrows`、`restrict_order`、`snap_sound`（[单元 2](lean/properties/gate/unit2-visibility/Unit2/Proofs.lean)） | 89,063 条合法序列穷举 |
| 代码模式（PTC） | 只有 `run_code` 能运行程序；未绑定、被隐藏或已取消的子调用不会运行；缺少任一层同意时不执行 | `only_run_code_runs_programs`、`unbound_never_runs`、`aborted_never_runs`、`missing_child_consent_prevents_perform`（[单元 3](lean/properties/gate/unit3-ptc/Unit3/Proofs.lean)） | 7,488 个输入穷举 |
| 调用身份 | 冻结执行字段后，实际执行、日志与观察者看到的是同一个调用 | `ran_as_logged`、`observed_as_logged`（[单元 4](lean/properties/gate/unit4-args/Unit4/Proofs.lean)）、`frozen_dispatch_agrees_with_journal`（[共享模型](lean/model/Model/SessionExecution.lean)） | 256 种插件动作穷举 |
| 沙箱与会话隔离 | 受限执行出错时不放行；其他会话的状态不受影响；撤销最后一项授权后拒绝写入 | `restricted_fault_never_runs`（[单元 6](lean/properties/isolation/unit6-sandbox-failure/Unit6/Proofs.lean)）、`other_session_unchanged`、`last_revocation_denies`（[单元 7](lean/properties/isolation/unit7-session-isolation/Unit7/Proofs.lean)） | 21 个沙箱用例；24 种配置的内核证书 |
| 网络 | 连接成功当且仅当已授权；移除端口不会放宽；代理转发需要调用运行、命令已启动、端口在白名单、资源匹配四者同时成立 | `connection_iff_authorized`、`removing_ports_never_widens`（[单元 8](lean/properties/isolation/unit8-network-isolation/Unit8/Proofs.lean)）、`forwarded_iff`（[服务定理](lean/model/Model/ServiceLaws.lean)） | 80 种 Seatbelt 配置的内核证书（macOS） |
| 受限写入 | 只有经过审批、仍在运行、写入根目录在启动时已授予的命令才能写文件 | `write_changes_require_approved_runner`、`approved_write_then_download`（[服务定理](lean/model/Model/ServiceLaws.lean)） | 单元 7 真实写入 |
| 审批 | 执行必须有批准；取消后保持取消；第一次决定生效且不再改变；多层 PTC 必须逐层同意 | `execution_requires_approval`、`cancelled_stays_cancelled`（[单元 5](lean/properties/approval/unit5-approval-binding/Unit5/Proofs.lean)）、`decision_is_final`（[有界活性](lean/model/Model/Liveness.lean)）、`ordered_grants_enable_write`、`missing_level_blocks_write`（[协议](lean/model/Model/Protocols.lean)） | SDK 576 组录制；单元 5 内核证书 |
| 队列与回合 | 领取幂等；已删除的项不会被领取；插话移入下一步，只被领取一次 | `claim_is_idempotent`、`removed_item_cannot_be_claimed`、`steer_then_step_claims_original_once`（[单元 14](lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean)） | 496 组录制 |
| 冷恢复 | 恢复后未决审批记为取消、未启动的卡保留工具名和参数；重启两次等于重启一次 | `restart_closes_pending_and_restores_header`、`restart_twice`（[会话](lean/model/Model/Session.lean)） | 恢复 180 组、会话断点 1,416 组；单元 21、23 内核证书 |
| 子代理与停止 | 停止的子调用拒绝迟到结果；被停止的调用即使 ID 被复用，之后也不能写文件、转发或接受有副作用的信号；任意深度的 PTC 子调用父子关系正确 | `stopped_child_rejects_late_results`（[系统](lean/model/Model/System.lean)）、`stopped_occurrence_survives_reuse`（[复用](lean/model/Model/RetiredCall.lean)）、`retired_suffix_has_no_command_effect`、`retired_surface_refuses`、`spawned_path_preserves_lineage` | Host 停止 60 种调度（两个版本一致） |
| 工具卡 | 按“轮、步、ID”区分的卡片，ID 复用时两次调用都保留；迟到的旧结果不影响新调用 | `occurrence_preserves_both`（[卡片](lean/model/Model/Cards.lean)）、`stale_suffix_preserves_new_occurrence`（[会话](lean/model/Model/Session.lean)） | 卡片 176 组、冷启动卡头 24 组 |
| 文件交付与进程 I/O | 只交付已发布清单中的字节；已打开的句柄在替换后仍返回原内容；TCP 字节守恒，读到 EOF 时已收齐 | `opened_bytes_come_from_manifest`、`revoke_and_replace`（[服务定理](lean/model/Model/ServiceLaws.lean)）、`inode_survives`、`bytes_conserved`、`peer_at_eof_has_all_bytes`（[进程](lean/model/Model/ProcessIO.lean)） | 文件服务差分（真实 SHA-256）；描述符 720 种、进程 I/O 720 种调度；单元 25 内核证书 |
| 跨层与交错 | 多会话日志投影到系统模型；执行器阶段、端口、PTC token 在任意事件交错下等于独立计算的值；信号是否被接受只取决于调用目录 | `journal_projects_to_system`（[投影](lean/model/Model/JournalSystem.lean)）、`runner_after_trace`、`ports_after_event`、`tokens_after_trace`（[交错](lean/model/Model/SessionInterleavings.lean)）、`admission_reads_directory`（[完整会话](lean/model/Model/FullSession.lean)） | 由上面各项的录制和差分覆盖 |
| 请求交错 | 领取到写入用户消息之间、提交准入期间完成的其他请求（新提交、插话、同 ID 重试、队列改插话）都等于某个原子顺序 | `window_without_stop_linearizes`、`admission_retry_admits_once`（[交错](lean/model/Model/Proofs/AwaitWindow.lean)） | 6 个真实 await 点、每版 60 种调度；35 种结果相同，25 种窗口内停止见第 10 项 |
| 有界活性 | 已受理消息在重启后经一次正常回合即被记录；答复、停止或重启使待定审批有决定；停止的调用在下次完成或重启时结束；任务结算或重启后进入终态 | `accepted_prompt_delivered`、`pending_approval_decided`、`stopped_call_ends`、`job_settles`、`settled_job_is_final`（[有界活性](lean/model/Model/Liveness.lean)） | 崩溃前缀扫描；system-stop；后台任务录制 |

### 证明不包括什么

- **模型与实现的等价性。** 没有证明 Lean 模型等价于完整的 TypeScript 实现；对应关系由上述有限输入上的证据确立。
- **事件原子性。** 模型假设每个事件一步完成。逐事件清单、崩溃前缀扫描和在真实 await 点暂停的交错测试检查了这一假设。插话在持久化层不满足它（第二部分第 8 处）；原版在领取与写入之间停止也会违反这条性质，修复版的 25 种窗口内停止均等价于领取之前停止（第 10 处）。[事件原子性](docs/EVENT-ATOMICITY.md)
- **环境。** 编译器、Node、操作系统、文件系统和 Lean 内核本身的正确性；Linux 和 Windows 沙箱后端没有部署证书。[信任基础](docs/TRUST-BASE.md)
- **范围之外的子系统。** 上下文压缩、模型流的内容与时序、远程访问与 SSH、设置、除调用身份以外的插件行为、Windows PowerShell 工具。
- **前提条件。** 日志到系统的投影假设公开 ID 等于工具调用 ID、同一会话内审批票据唯一、领取来自同一个 inbox。
- **活性的环境义务。** 有界活性不保证环境最终会给出触发事件，例如模型流不返回、用户不答复。

---

## 二、没能证明的：实现上不成立的规格（10 处）

下表每一行是一条我们写下的规格。在原版（`2e39e70`）真实实现上，都观察到了违反它的运行。十个修复分别作为一个提交纳入基线。

| # | 应当成立的性质 | 实现中的反例 | 修复后的定理与实测 | 严重度 | 状态 |
| --- | --- | --- | --- | --- | --- |
| [1](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/1) | 同一批工具调用的日志总能读回 | 批内 ID 重复时两个工具都执行，之后会话打不开（`original_duplicate_breaks_readback`） | `reject_entire_duplicate_batch`、`admitted_batch_is_readable`；单元 31 两版内核证书 | 高 | 有补丁 |
| [2](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/2) | 已受理且未被显式丢弃的消息在崩溃恢复后仍会交付 | 领取后、写入历史前崩溃，消息丢失，同 ID 重试被去重（`original_loses_claim_on_retry`、`original_claim_never_delivered`） | `repaired_preserves_prompt`、`accepted_prompt_delivered`；恢复录制 60/180 处两版不同，前缀扫描 0 对 627；丢弃回执落盘后两次冷打开均未重新入队 | 中 | 有补丁 |
| [3](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/3) | 冷加载后，未启动的工具卡保留工具名和参数 | 卡头为空，看不出哪个调用没运行 | `restart_closes_pending_and_restores_header`；卡头录制 2/4 处两版不同 | 中低 | 有补丁 |
| [4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4) | 每次调用对应一张独立的工具卡 | 调用 ID 复用时两张卡合成一张（`raw_key_overwrites_first`、`reused_card_rows`） | `occurrence_preserves_both`、`stale_suffix_preserves_new_occurrence`；卡片录制 136/176 处两版不同 | 中低 | 有补丁 |
| [5](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/5) | 实际执行、日志与观察者看到的是同一个调用 | 插件可以改写工具名和参数，256 种组合中 170 种不一致（`original_dispatch_can_disagree`） | `frozen_dispatch_agrees_with_journal`、`ran_as_logged`；修复版 0/256 违例，另有 192 组字段证书、12 条 Chrome 回归 | 低 | 有补丁，执行对象封闭，只允许临时替换信号 |
| [6](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/6) | 崩溃时待定的审批会得到决定 | 日志里永远缺这条决定（`original_leaves_ask_open`、`original_restart_leaves_approval_pending`） | `pending_approval_decided`；前缀扫描 0 对 305 | 低 | 有补丁 |
| [7](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/7) | 版本链接只返回该版本的内容 | 先查版本、后读内容，旧链接在替换后得到新内容（`send_after_replace` 的原版分支） | `send_after_replace` 的快照分支；单元 25 两版内核证书 | 低 | 有补丁 |
| [8](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/8) | 插话移动前后的任意持久化前缀中，消息恰在一个队列 | 原版撕裂批次只留下移除，同 ID 重试不重新入队 | `atomic_move_survives_restart`；JSONL、zstd 和 SQLite 冷启动 | 中低 | 有补丁，已入基线 |
| [9](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/9) | 冷打开后本会话未完成的任务登记有结算记录 | 原版前缀扫描有 10 次 `job-unsettled` | 全日志配对、部分补记及连续两次恢复；单元 38 真实 Host | 低 | 有补丁，已入基线 |
| [10](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/10) | 普通 Web 停止不会丢掉已领取、未写入历史的消息 | 停止落在领取与 `user/message` 之间，消息丢失，同 ID 重试不重新入队（`stop_in_window_loses_target`、`stop_in_window_not_linearizable`） | `restoring_cancel_linearizes`；修复版 60/60 与模型一致，两版恰在 25 种窗口内停止上不同，前缀扫描 0 对 200 | 中 | 有补丁 |

第 10 项的基线补丁只修复普通 Web 停止。显式丢弃后、回合关闭前的冷恢复属于第 2 项，由 Issue 2 提交里的丢弃记录 `agent/inbox/claims-discarded` 修复。[范围与对照](findings/10-cancel-drops-claimed-prompt/README.md)

严重度看两点：后果多重，触发是否需要罕见条件。按影响分三类：#1 会导致会话打不开；#2、#8 和 #10 会丢失已受理的用户消息，其中 #2 只需进程崩溃，#8 需要存储层的撕裂写入，#10 只需用户在回合刚领取输入时按下停止；#3、#4 只影响界面，日志本身正确；#5、#6、#7、#9 违反文档承诺，未观察到实际危害，其中 #6 和 #9 只影响审计记录。

**背景。** 下文的「通俗地说」都基于同一个前提：DeepSeek Harness 是 AI 和真实世界之间的中间人。AI 提出「我要运行某个工具」，Harness 负责检查、征求用户同意、真正执行，并把每一步记进会话日志；网页界面根据日志显示给用户看。

### 每一处的详细分析

每一处问题各有一个文件夹，内容包括现象、触发条件、证据、模型定理、修复补丁和复核意见。

1. [同一批工具调用里 ID 重复，会话日志读不回来](findings/01-duplicate-batch-ids/README.md)
2. [Host 崩溃弄丢已取走、未写入历史的用户消息](findings/02-claimed-prompt-lost-on-crash/README.md)
3. [冷加载时，「未启动」工具卡没有工具名和参数](findings/03-unstarted-card-header/README.md)
4. [调用 ID 被复用时，两张工具卡合成一张](findings/04-reused-id-merges-cards/README.md)
5. [插件能改写工具名和参数，执行与日志不一致](findings/05-plugin-rewrites-identity/README.md)
6. [崩溃时待批的审批，日志里永远缺「决定」](findings/06-pending-approval-undecided/README.md)
7. [文件被替换时，旧版本链接返回新内容](findings/07-stale-version-link/README.md)
8. [插话的日志批次被截断后，已受理的消息丢失](findings/08-steer-split-loses-prompt/README.md)
9. [崩溃后后台任务的登记永远没有结算记录](findings/09-unsettled-job-registration/README.md)
10. [在领取与写入历史之间停止回合，已受理的消息丢失](findings/10-cancel-drops-claimed-prompt/README.md)

---

### 编号对照与补丁

本文编号与旧版「10 项候选」的顺位不同。下表给出每条对应的旧顺位、单元目录、Lean 文件里发现它的检查，以及修复补丁。

| 本文 | 旧顺位 | 单元目录 | 发现它的 Lean 检查 | 修复补丁 |
| --- | --- | --- | --- | --- |
| #1 同批重复 ID | 第 2 项（31①） | [evidence/agents/unit31-same-turn-calls](docs/history/agents/unit31-same-turn-calls.md) | `Unit31.lean`：`replayable`，`judge` 的 `readback` 检查 | [fix-duplicate-tool-batch.diff](evidence/agents/unit31-same-turn-calls/fix-duplicate-tool-batch.diff) |
| #2 崩溃丢消息 | 第 1 项（21） | [evidence/recovery/unit21-host-crash-recovery](docs/history/recovery/unit21-host-crash-recovery.md) | `Unit21.lean`：`restoreAdmission`，`judge` 的最后一项检查 | [领取恢复](evidence/recovery/unit21-host-crash-recovery/fix-claimed-prompt.diff)、[丢弃回执](evidence/turns/unit17-stop-boundary/fix-durable-claim-discard.diff) |
| #3 未启动卡缺字段 | 第 8 项（34） | [evidence/recovery/unit34-unstarted-step](docs/history/recovery/unit34-unstarted-step.md) | `Unit34.lean`：`webCards`，`judge` 的 "wrong restored cards" 检查 | [fix-unstarted-card-head.diff](evidence/recovery/unit34-unstarted-step/fix-unstarted-card-head.diff) |
| #4 卡片合并 | 第 5 项（30，跨轮）、第 4 项（31②，同轮） | [evidence/agents/unit30-child-rewake](docs/history/agents/unit30-child-rewake.md)、[evidence/agents/unit31-same-turn-calls](docs/history/agents/unit31-same-turn-calls.md) | `Unit30.lean`：`render`；`Unit31.lean`：`chatCards` | [fix-web-tool-card-turn.diff](evidence/agents/unit30-child-rewake/fix-web-tool-card-turn.diff)、[fix-web-tool-card-step-standalone.diff](evidence/agents/unit31-same-turn-calls/fix-web-tool-card-step-standalone.diff) |
| #5 插件改写身份 | 第 7 项（4） | [evidence/gate/unit4-args](docs/history/gate/unit4-args.md) | `Unit4.lean`：`clauses`（smh 穷举 256 组，拒绝 170 组） | [Issue 5 修复提交](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/254a15cc185759b71402aa765baff64036f6de95) |
| #6 审批缺终态 | 第 6 项（23） | [evidence/approval/unit23-approval-host-crash](docs/history/approval/unit23-approval-host-crash.md) | `Unit23.lean`：`closeAudit`，`judge` 的 `missingTerminalReason` | [fix-pending-approvals-standalone.diff](evidence/approval/unit23-approval-host-crash/fix-pending-approvals-standalone.diff) |
| #7 旧版本链接 | 第 3 项（25） | [evidence/isolation/unit25-revocation](docs/history/isolation/unit25-revocation.md) | `Unit25.lean`：`checkVersion` | [fix-media-content-version.diff](evidence/isolation/unit25-revocation/fix-media-content-version.diff) |
| #8 插话截断丢消息 | 后续发现 | [插话冷恢复回归](evidence/shared/steer-recovery/steer-recovery.e2e.ts) | [removed_loses_prompt_on_retry](lean/model/Model/Proofs/SteerRecovery.lean#L17) | [基线补丁](evidence/turns/unit14-queue-claim/fix-atomic-queue-steer.diff) |
| #9 任务登记无结算 | 后续发现 | [崩溃前缀扫描](evidence/shared/crash-prefix-sweep.ts) | 扫描的 `job-unsettled` 配对检查 | [基线补丁](evidence/recovery/unit38-job-host-crash/fix-interrupted-job-audit.diff) |
| #10 停止丢已领取消息 | 后续发现 | [await 点交错测试](evidence/shared/await-interleavings.e2e.ts) | [restoring_cancel_linearizes](lean/model/Model/Proofs/AwaitWindow.lean) | [基线补丁](evidence/turns/unit17-stop-boundary/fix-cancel-claimed-prompt.diff) |
| 不再列为问题 | 第 9 项（35） | [evidence/ui/unit35-paged-card](docs/history/ui/unit35-paged-card.md) | — | 作为 #3 的分页回归用例 |
| 不再列为问题 | 第 10 项（36） | [evidence/ui/unit36-paged-unknown](docs/history/ui/unit36-paged-unknown.md) | — | 作为回归用例 |


---

### 不再列为问题

**单元 35 · 分页只补入声明时，未启动卡不刷新。** 在干净原版上，不管怎么分页，未启动卡本来就缺字段（就是 #3）；单打 35 的补丁没有任何变化。只有先打了 #3 的补丁，这个刷新时机问题才看得见，而且触发它的「结果先到、声明后补」分页是测试夹具截出来的。真实 Host 的一页里，声明和结果是一起的。结论：不是原版上的独立缺陷，作为 #3 的分页回归用例保留。

**单元 36 · 分页只补入声明时，结果未知卡缺字段。** 结果未知的调用有真实的 `tool/call` 事件，实测的正常加载（含真实分页）都显示了正确字段。测试把首包里的启动事件换成别的事件、再单独补声明时，观察到字段缺失。单独移植 36 的补丁也不能通过回归。目前只在这个受控对照中复现，保留为回归用例。

---

### 其他发现（不是缺陷，供参考）


**文档自相矛盾，需要维护者决定。**
- **工具作用域是否继承**（Q4）：Glossary 说是两层扁平结构；工具文档和代码是「预设 → agent」的链式继承。按 Glossary 建模有 12,320 个用例与实现不符。[单元 2](docs/history/gate/unit2-visibility.md)
- **预设的 `allow` 能否挡住自己注册的工具被子级继承**（Q5）：文档措辞有歧义，代码按整条链过滤。生产代码目前只在 agent 上设限制，所以暂无实际影响。[单元 2](docs/history/gate/unit2-visibility.md)
- **钩子能改调用的哪些部分**（Q3）：流水线概览说三个 waterfall 都能改写调用，工具文档说名字和参数不能改。这正是 #5 的文档根源。[单元 4](docs/history/gate/unit4-args.md)
- **不可执行的工具是否还要审批**（Q1）：未知工具会先经过策略和审批，最后才返回 `UNKNOWN_TOOL`。用户可能会被问一个最终根本跑不了的调用。[单元 1](docs/history/gate/unit1-gate.md) · [单元 3](docs/history/gate/unit3-ptc.md)

**上游讨论帖复查。**
- [#453](https://github.com/deepseek-ai/deepseek-harness/discussions/453)（并发审批串单）、[#5885](https://github.com/deepseek-ai/deepseek-harness/discussions/5885)（后端待批但界面无卡片）：在 `2e39e70` 上均未复现。[单元 9](docs/history/approval/unit9-web-approval.md) · [单元 15](docs/history/approval/unit15-approval-recovery.md)
- [#10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)（切到 Auto review 后调用被误取消）：当前版本未复现。在原帖对应的旧版 `0.2.1-rc.2` 上找到一条能造成持续误取消的路径：Auto review 卸载时，第一次读权限碰到已失效的上下文而抛错，后续清理被跳过，会话留在 Auto 状态，旧监听器已关闭，之后的调用都在审核前被取消。上游提交 `08e48f34b5` 已改掉这处读取。这条路径是否就是原帖的成因，需要原帖的 Windows 配置和日志才能确定。[单元 10](docs/history/approval/unit10-auto-review-switch.md) · [单元 11](docs/history/approval/unit11-auto-review-reload.md) · [单元 12](docs/history/gate/unit12-tool-removal.md)

单元 32–52 的其他验证（冷恢复、后台任务、PTC 预算与网络、文件投递等）没有发现新缺陷，结果见 [`docs/history/`](docs/history/README.md) 下各单元的报告。

---

### 复核方法与边界

**模型定理与有限输入比对。** 单元 1 的 Lean 定理对模型中的任意守卫列表成立。任一守卫拒绝，工具体就不会运行；增加守卫只能收紧放行条件；重排同一组守卫不改变工具体是否运行。实现侧另外枚举了 21,000 个输入并比较模型和 TypeScript 的输出。单元 2–5 也枚举了各自定义的有限输入域，其中单元 4 的 256 种插件动作组合直接用于核对执行和审计。单元 6–8 在模型中证明性质，再与指定环境和场景的真实运行比较，分别覆盖 21 个沙箱用例、24 组文件权限回放和 80 组 Seatbelt 网络用例。[守卫定理](lean/properties/gate/unit1-gate/Unit1/Proofs.lean) · [单元 4](docs/history/gate/unit4-args.md) · [单元 6](docs/history/isolation/unit6-sandbox-failure.md) · [单元 7](docs/history/isolation/unit7-session-isolation.md) · [单元 8](docs/history/isolation/unit8-network-isolation.md)

**系统测试中的 Lean 判定器。** 从单元 9 起，许多单元把可执行的 Lean 规格用作测试预言机（oracle）。测试驱动真实 Host、浏览器或文件系统，采集日志、界面和副作用，再用判定器及测试断言核对这条实际轨迹。例如，单元 31① 在原版上观察到两个工具体均已执行，正式读取器随后拒绝打开该会话；修复后，同一场景在执行前拒绝了重复 ID，日志仍可读。模型定理证明的是所定义规则的性质，运行结果给出实现偏离规格的具体反例，补丁回归说明已测场景恢复了预期行为。十项实现结论的证据来自这些运行记录；本项目没有建立 Lean 模型与完整 TypeScript 实现之间的等价性证明。[单元 9](docs/history/approval/unit9-web-approval.md) · [单元 31](docs/history/agents/unit31-same-turn-calls.md)

这次复核（2026-11-22）在一份干净的 `2e39e70` 检出上逐条阅读相关源码，确认每个现象都有对应的代码原因，并核对了文档原文。#5 重新运行了探针，结果与原记录一致。其余各项的 Chrome / 真实 Host 结果沿用各单元原有的实测记录，这次没有重跑。#3 中「分叉也会触发」的结论只来自读代码。

旧版本的完整记录（包括每次独立基线复核的细节）见分支 `codex/internal-issue-summary-review` 的提交 [a7e3b2f](https://github.com/Catenaris-Labs/deepseek-harness-proof/blob/a7e3b2f/issue_summary.md)。

---

## 三、修复的回归验证：修复只改变了该改变的

第二部分证明的是「修复后 bug 不再出现」。这一部分回答另一个问题：修复有没有顺带改变别的行为。做法是给每个修复写下它的**触发条件**，然后在模型和实现两侧检查：触发条件之外，修复版与原版完全相同；触发条件之上，修复确实改变了结果。触发条件按修复的语义写出，不按观察结果调整，每一项都配有故意写错触发条件或故意破坏结果的反向对照。

| 修复 | 触发条件 | 模型侧 | 实现侧 |
| --- | --- | --- | --- |
| #1 批内重复 ID | 批内有重复调用 ID | 单元 31 证书模板 `frame`：两版写入器恰在触发条件上不同 | 修复版单元 31 证书由内核证明：40 个输入中非触发的，修复版实现满足原版规格 |
| #2 已领取消息 | 重启时有已领取、未写入历史的输入 | `recovery_frame`：对任意会话历史成立；`quiet_iff_restart_unchanged`：条件是精确的 | 单元 21 证书（180 个输入）；原版 Host 的 3,550 个日志前缀交给两版冷恢复，修复版改变的 657 个前缀全部是放回的已领取输入，逐条在前缀中核实 |
| #5 调用身份 | 实际运行的插件阶段尝试整体替换身份 | `ToolIdentityCertificate.frame`，只考虑先前阶段没有中断的动作 | 每版 256 组动作另加 192 组字段观测（`fieldFrame`）。漏掉后置替换或父 token 写入的两项反向对照均被拒绝。单元 37 在 Chrome 核对 12 个用例，其中七个分别检查获批后的字段写入 |
| #2 显式丢弃 | 持久记录列出已领取的消息 ID | `discarded_claim_after_restart` 覆盖任意中间历史。只要期间没有重新领取该 ID，`discard_restart_does_not_enqueue` 保证最终重启保留其队列条目的来源、顺序和份数。`recovery_without_discard` 覆盖所有无标记历史 | 历史基线与当前 Host 在丢弃确认后被杀，各冷打开两次。补充回归覆盖回执挂起时销毁与子代理停止、回执失败时销毁、归档及 ACP 通知 |
| #6 待定审批 | 重启时有未决审批 | 同上，单元 23 证书模板 `frame` | 单元 23 证书（540 个输入）；同一组前缀中改变 61 个，全部是关闭未决审批 |
| #7 版本链接 | 读取元数据和读取内容之间文件被替换 | 单元 25 证书模板 `frame` | 单元 25 证书（96 个输入） |
| #3、#4 界面修复 | #3：卡片未启动、分页时声明晚于结果到达、结果未知；#4：调用 ID 跨回合或跨步骤复用 | `raw_rows_match_occurrence`：调用 ID 不复用时两种键法的卡片行相同 | 从原版到修复版逐个提交录制工具卡组件（卡片 176、冷启动卡头 24、分页窗口 172 组）：这两个提交各自只在自己的触发条件上改变结果，其余八个提交不改变工具卡 |
| #8 插话原子移动 | 插话移动被截断 | 截断前与写完后的两条定理对两版都成立 | 真实 Host 的 10 种截断中，两版只在被截断的移动和领取截断（属于 #2）上不同 |
| #9 任务结算 | 重启时有未结算的登记 | `closers_only_settle_pending`：只追加结算，没有未结算登记时什么都不补 | 原版日志前缀中只有 2 个前缀多出结算；运行中的任务录制两版相同 |
| #10 停止丢消息 | 请求序列中含停止 | `restore_frame`：对任意不含停止的请求序列和任意位置，两版相同 | 真实 Host 的 60 种 await 调度，两版恰在 25 种窗口内停止上不同 |

另有四组真实录制要求两版逐字节相同：系统停止 60 组、审批 576 组、inbox 496 组、后台任务 1 组。

**这些结论的边界。** 回归验证只覆盖已建模、已录制的路径。它能说明「在这些路径上，修复只改变了预期的行为」，不能说明「没有任何回归」。#10 的第一版补丁让子代理中断后卡死，就发生在当时模型和录制都没有覆盖的调用方上，是上游单元测试发现的；修复版现在把这两个子代理测试纳入了 `check.sh`。证书模板中的定理只在 `check.sh` 生成证书时编译，公理审计通过证书中的回归定理间接覆盖它们。[性质追溯表的回归一节](docs/PROPERTIES.md)

