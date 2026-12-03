# 单元 9–52 的 Lean 模型与实现证据

这些规格贯穿从提交任务到交付结果的链路。每行链接到可执行的 Lean 定义和定理，列出决定结论的事件、身份或数据，再指出在哪条真实实现路径上做了对照。各单元报告保留当时的实验条件及计数。

按新版 smh 流程，单元 1–52 和 side-lookup 全部完成了所有步骤：附上游出处的编号规则、两版固定的 trace、模型与真实代码对照、两版独立 judge，以及三路变异测试并说明每个存活变异体。只能通过 Web 或真实 Host 观察的规则，用该用例录制的观察与模型对照、由独立 judge 判定；没有组件入口的 14 个单元同时以该用例作为变异测试的实现。[逐单元进度](SMH-ALIGNMENT.md) [逐单元盘点](history/smh-alignment-inventory.md)

**如何读结论。** 例如单元 31 的模型接收两份输入：批内声明序列和结果完成序列。写入器产生事件，读取器独立重放。Lean 证明，对任意长度的批次，只要完成序列是声明序列的排列，回读成功就等价于批内 ID 唯一。Chrome 回归检查具体 Host 产生的日志和工具卡。另一个测试将有限域里的每对输入分别送给 Lean 和生产 TypeScript 的日志关系校验器，包含缺少结果和多出结果的输入。

## smh 升级后的共享模型与回放

smh 锁定到 `5d52be8`（与 `a1f8d71` 相比只改了仓库链接；`a1f8d71` 与 `dc11554` 相比 Lean 库未变；命令行只有 `smh trace view` 改为也按带命名空间的全名查找声明，其余是文档和 skill 的重组）。下表按编译通过的精化声明列出各工程的会话投影和协议使用方。函数级精化继续检查原有的单次调用性质；状态机精化另对每条声明的输入字母表及任意长度的序列成立。实际 TypeScript 的对照范围见后面的录制与组件表。[共享会话](../lean/model/Model/Session.lean) · [共享协议](../lean/model/Model/Protocols.lean) · [检查入口](../check.sh)

<a id="protocol-consumers"></a>

### 协议的实际使用方

`sessionMachine` 和 `hostJournal` 的输入类型分别包含所有会话与路由事件。`scopedHost` 需要已登记状态，并通过 `b.allowed` 限制事件。`sessionProtocol` 只接收编码器提供的输入；`inFlightProtocol` 还要求调用已声明且正在运行。组件状态机另行计数。下表按精化类型中**源机器**的声明统计。[检查脚本](../evidence/shared/check-session-coverage.py)

早先的 32 条记录观察器已删除。它们只过滤事件记录再重放到目标机器，对任意解码器和任意目标都成立，会话忽略的输入也会被它们消费，因而不能说明会话语义。检查脚本现在拒绝以记录为源的精化。删除后，原先靠观察器凑满两个使用方的协议中，`addressedReceipt`、`handoffReceipt` 和 `selectedSource` 只剩一个单元使用，已分别移入单元 24、48、47；`journalCursor`、`launchStages`、`reservationBook` 和 `windowBounds` 由共享会话模型直接组合，表中以“共享会话模型”计为一个使用方。每个共享协议仍须至少有两个语义使用方。

完整事件的 18 条直接投影包括审批面板断线／重连、流停止及页边界等。另有 43 条保留单元状态及相关的领域状态。协议内输入用原单元转移计算；解码器证明被识别的输入确能编码回同一事件，且覆盖全部可编码输入。遇到其他事件，领域状态机先处理事件，再取单元的读值。单元 2 给出一个可区分的交错：捕获后释放得到 `(true,true)`，中间插入重启再释放得到 `(false,false)`。另有一般反例证明，同一空回调列表无法反推调用是否已登记。63 条 `Tracks` 仅按读值计数，表中完整事件精化另要求逐步转移证明。[完整事件转移](../lean/model/Model/ProtocolExecution.lean) · [单元 2](../lean/properties/gate/unit2-visibility/Unit2/Proofs.lean) · [字段与路由](../lean/model/Model/FullSession.lean)

函数契约描述单次求值。继此前合并 15 条后，Lean 对其余 41 条逐项展开定义并比较 `Smh.FnRefinement.agrees` 的左右两侧。单元 9、20、29、33、35、38、39、52 中有 8 条可由定义相等直接得出，已去掉重复声明。保留的 33 条继续经过相同检查。部分证明只需按输入分情况，因此这些契约始终与多步行为分列。[审计脚本](../evidence/shared/check-lean-models.py) · [共享函数](../lean/model/Model/Core.lean)

实时调用写 `text` 时检查运行槽；不存在、已停止或已得出结果时，整个会话保持原状。PTC 的 deadline 在运行中的求值上创建。Lean 证明未声明时收到 deadline，之后声明调用并收到第一个回调，该回调仍会被接收；已退役调用收到 deadline 保持原状。未声明时人为注入超时是模型反例输入。本轮另跑单元 44 的 9 条 Node PTC 用例，含两个执行模式中的真实超时及后续调用。[生产计时器](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/src/worker.ts#L125) · [门控定理](../lean/model/Model/FullSession.lean)

后台追加针对具体调用位置和 Job ID，只向已登记且仍在运行的任务追加非空块。Web Host 在真实工具体内登记有所有者的任务，停止子调用时保留任务，结算任务后拒绝迟到输出。客户端的页、响应字节计数和日志游标可以早于当前加载窗口中的调用声明。对任意调用、任意长的观察信号序列，`signal_trace_preserves_effects` 证明调用槽、服务状态、文件快照、队列与持久调用日志保持原值。获授权的对端答复可以结算对应审批。服务端打开文件、实际执行及文件写入使用各自的准入规则。[全部信号的准入分支](../lean/model/Model/Session.lean) · [实测](../evidence/shared/system-stop.e2e.ts)

每个指定输入协议的 `InHost` 定理接收完整路由事件和任意起始 Host。组件的同名定理另证明两种替换性质。第一种按会话分配实例，允许输入来自 Host 或显式组件接口，按持久、进程或指定调用的生命周期决定保留与回收。第二种允许客户端根据公开视图选择输入，再把结果作为真正的 `hostJournal` 动作提交。归纳结论比较两次独立执行的全部 Host 状态和组件公开值。`commits_agree` 还证明两边逐次发给 Host 的操作序列相同。`erases_to_hostJournal` 证明在原 Host 重放这些操作可以还原安装组件后的 Host 状态；当输入全是原生事件时，重放序列就是原输入。前提是客户端通过该组件的公开接口读取状态。这里没有假设两条轨迹最后相等。[组合与归纳证明](../lean/model/Model/HostContext.lean)

表末的“固定原生输入”还要求一条具体的解码等式。例子包括单元 39 把实际日志字节送入具体读取游标、45 把实际响应块送入累积缓冲，以及 9 的审批面板。单元 1 有一个带反馈的客户端，首次守卫拒绝会写入原审批的决定。单元 15 的挂载代际有不同的信息来源。两次不同代际的挂载产生相同的原生日志但不同的网关状态；加入显式挂载通知后，Lean 证明旧答复被忽略、新答复写入原审批。这两条证据使用固定的模型连接方式，未额外声称生产代码中的任意插件均采用该方式。[守卫反馈](../lean/properties/gate/unit1-gate/Unit1/Proofs.lean) · [窗口代际](../lean/properties/approval/unit15-approval-recovery/Unit15/Proofs.lean)

**崩溃一致性与有界活性。** 模型事件与上游操作的对应、每个操作写入的记录及记录之间是否隔着 `await`，见逐事件清单。前缀扫描用两条基线各自的冷恢复打开原版 186 份及修复版 187 份真实 Host 日志的每个记录前缀和每个部分修复，结果按基线限定允许出现的违反类型。`Liveness.lean` 给出已受理消息、待定审批、停止的调用和后台任务的四条有界活性，以及原版的反例。[事件原子性](EVENT-ATOMICITY.md) · [有界活性](../lean/model/Model/Liveness.lean)

<!-- session-coverage:begin -->

按各精化原本接收的输入分类，共 173 条语义状态机精化。其中 18 条直接投影完整事件，43 条以完整事件驱动带领域状态的单元机器，4 条投影已登记的 Host 窗口，58 条只允许显式编码的会话事件，50 条连接组件或局部协议。前述 58 条各有全 Host 事件重放定理，50 条各有组件替换后 Host 操作与状态相等的定理，明细见本节末表。另有 33 条函数精化。53 个工程另有 63 条字段定理把实际读取值接到完整会话事件序列。只过滤事件记录、不读取会话状态的记录观察器不算语义证据，检查会拒绝它们。

| 协议 | 直接引用的语义精化所在工程 |
| --- | --- |
| `approvalWindow` | 9、15、共享会话模型 |
| `byteCursor` | 39、40、45、共享会话模型 |
| `checkedJournal` | 31、32 |
| `currentValue` | 4、7、8、15、30、37、49、50 |
| `firstDecision` | 12、15、33、42 |
| `followBuffer` | 19、38、40、共享会话模型 |
| `guardScan` | 1、49 |
| `historyFeed` | 1、22、27、28、31、32、39、共享会话模型 |
| `journalCursor` | 20、共享会话模型 |
| `launchStages` | 6、共享会话模型 |
| `liveOutput` | 17、44、共享会话模型 |
| `orderedConsent` | 3、52、共享会话模型 |
| `pageHead` | 35、36 |
| `receiptIndex` | 13、46、共享会话模型 |
| `registration` | 11、12、共享会话模型 |
| `reservationBook` | 51、共享会话模型 |
| `reviewedDispatch` | 16、17、共享会话模型 |
| `snapshotLifetime` | 2、3、side-lookup、共享会话模型 |
| `streamBuffer` | 18、42、共享会话模型 |
| `tokenLineage` | 26、27、共享会话模型 |
| `watchedReview` | 10、11、共享会话模型 |
| `windowBounds` | 41、共享会话模型 |

| 工程 | 完整事件直接投影 | 完整事件带领域状态 | 已登记 Host 窗口 | 指定事件集 | 任意交错的字段定理 | 单次函数等式 |
| --- | --- | --- | --- | --- | --- | --- |
| [1](../lean/properties/gate/unit1-gate/Unit1/Proofs.lean) | `guardsAcrossSession` | — | — | `sessionField` | `sessionFieldMixed` | `sharedRefinement` |
| [2](../lean/properties/gate/unit2-visibility/Unit2/Proofs.lean) | — | `sessionFieldExecution` | — | `sessionField` | `sessionFieldMixed` | `sharedRefinement` |
| [3](../lean/properties/gate/unit3-ptc/Unit3/Proofs.lean) | — | `sessionBindingExecution`、`nestedPolicyExecution`、`bindingLifetimeExecution` | — | `sessionBinding`、`nestedPolicy`、`bindingLifetime` | `sessionBindingMixed`、`nestedPolicyMixed`、`bindingLifetimeMixed` | `sharedRefinement` |
| [4](../lean/properties/gate/unit4-args/Unit4/Proofs.lean) | — | `registryAdmissionExecution` | — | `registryAdmission` | `registryAdmissionMixed` | — |
| [5](../lean/properties/approval/unit5-approval-binding/Unit5/Proofs.lean) | — | `answerExecution` | `routedApprovalRefinement` | `answerInputs` | `decisionAtMixed`、`answerInputsMixed` | — |
| [6](../lean/properties/isolation/unit6-sandbox-failure/Unit6/Proofs.lean) | — | `sessionLaunchExecution` | — | `sessionLaunch` | `sessionLaunchMixed` | `sharedRefinement` |
| [7](../lean/properties/isolation/unit7-session-isolation/Unit7/Proofs.lean) | — | `sessionWriteGrantExecution` | — | `sessionWriteGrant` | `sessionWriteGrantMixed` | — |
| [8](../lean/properties/isolation/unit8-network-isolation/Unit8/Proofs.lean) | `sessionAllowlist` | — | — | — | `allowlistMixed` | `sharedRefinement` |
| [9](../lean/properties/approval/unit9-web-approval/Unit9/Proofs.lean) | `sessionFieldExecution` | — | — | `sessionField` | `sessionFieldMixed` | — |
| [10](../lean/properties/approval/unit10-auto-review-switch/Unit10/Proofs.lean) | `sessionFieldExecution` | — | — | `sessionField` | `sessionFieldMixed` | — |
| [11](../lean/properties/approval/unit11-auto-review-reload/Unit11/Proofs.lean) | `sessionFieldExecution`、`reviewAcrossReloadExecution` | — | — | `sessionField`、`reviewAcrossReload` | `sessionFieldMixed`、`reviewAcrossReloadMixed` | — |
| [12](../lean/properties/gate/unit12-tool-removal/Unit12/Proofs.lean) | `providerRegistrationExecution` | — | — | `providerRegistration` | `providerRegistrationMixed` | `sharedRefinement` |
| [13](../lean/properties/turns/unit13-prompt-dedup/Unit13/Proofs.lean) | `receiptAcrossSession` | — | — | `durableReceipt` | `durableReceiptMixed` | `sharedRefinement` |
| [14](../lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean) | — | `claimExecution` | `routedClaims` | `claimInputs` | `waitingAtMixed`、`claimInputsMixed` | `sharedRefinement` |
| [15](../lean/properties/approval/unit15-approval-recovery/Unit15/Proofs.lean) | `sessionWindowExecution` | — | — | `sessionWindow` | `sessionWindowMixed` | `sharedRefinement` |
| [16](../lean/properties/approval/unit16-auto-review-failure/Unit16/Proofs.lean) | — | `sessionFieldExecution` | — | `sessionField` | `sessionFieldMixed` | `sharedRefinement` |
| [17](../lean/properties/turns/unit17-stop-boundary/Unit17/Proofs.lean) | — | `reviewBeforeStopExecution` | — | `reviewBeforeStop` | `reviewBeforeStopMixed` | `sharedRefinement` |
| [18](../lean/properties/turns/unit18-model-stream-retry/Unit18/Proofs.lean) | `sessionFieldExecution` | — | — | `sessionField` | `sessionFieldMixed` | `sharedRefinement` |
| [19](../lean/properties/recovery/unit19-tool-job-results/Unit19/Proofs.lean) | — | `sessionJobBufferExecution` | — | `sessionJobBuffer` | `sessionJobBufferMixed` | — |
| [20](../lean/properties/recovery/unit20-result-stream-recovery/Unit20/Proofs.lean) | — | `sessionNextRowExecution` | — | `sessionNextRow` | `sessionNextRowMixed` | — |
| [21](../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean) | — | `claimExecution` | `routedRestoredQueues` | `claimInputs` | `restoredAtMixed`、`claimInputsMixed` | `sharedRefinement` |
| [22](../lean/properties/delivery/unit22-file-delivery/Unit22/Proofs.lean) | — | `manifestProjectionExecution` | — | `manifestProjection` | `manifestProjectionMixed` | `sharedRefinement` |
| [23](../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean) | — | `coldDeliveryRefinementExecution` | — | `coldDeliveryRefinement` | `coldDeliveryRefinementMixed` | `sharedRefinement` |
| [24](../lean/properties/isolation/unit24-web-identity/Unit24/Proofs.lean) | — | `sessionPeerReceiptExecution` | — | `sessionPeerReceipt` | `sessionPeerReceiptMixed` | `sharedRefinement` |
| [25](../lean/properties/isolation/unit25-revocation/Unit25/Proofs.lean) | `fileProjection`、`routedFileRefinement` | `responseRefinementExecution` | — | `responseRefinement` | `responseRefinementMixed` | `sharedRefinement` |
| [26](../lean/properties/gate/unit26-call-identity/Unit26/Proofs.lean) | — | `sessionParentsExecution` | — | `sessionParents` | `sessionParentsMixed` | — |
| [27](../lean/properties/agents/unit27-concurrent-lineage/Unit27/Proofs.lean) | — | `sessionParentsExecution` | — | `sessionParents` | `sessionParentsMixed` | — |
| [28](../lean/properties/agents/unit28-sibling-agents/Unit28/Proofs.lean) | — | `sessionSlotResultExecution` | — | `sessionSlotResult` | `sessionSlotResultMixed` | — |
| [29](../lean/properties/agents/unit29-sibling-cancel/Unit29/Proofs.lean) | — | `completionExecution` | `routedChildRefinement` | `completionInputs` | `noticeAtMixed`、`completionInputsMixed` | `sharedRefinement`、`completionRefinement` |
| [30](../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean) | — | `occurrenceRefinementExecution`、`staleRefinementExecution` | — | `occurrenceRefinement`、`staleRefinement` | `occurrenceRefinementMixed`、`staleRefinementMixed` | `sharedRefinement`、`completionRefinement`、`noticeRefinement` |
| [31](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean) | — | `sessionWriterExecution` | — | `sessionWriter` | `sessionWriterMixed` | — |
| [32](../lean/properties/recovery/unit32-call-restart/Unit32/Proofs.lean) | — | `sessionClosedLogExecution` | — | `sessionClosedLog` | `sessionClosedLogMixed` | — |
| [33](../lean/properties/recovery/unit33-interrupted-step/Unit33/Proofs.lean) | — | `sessionRecoveredResultExecution` | — | `sessionRecoveredResult` | `sessionRecoveredResultMixed` | — |
| [34](../lean/properties/recovery/unit34-unstarted-step/Unit34/Proofs.lean) | — | `headerRefinementExecution` | — | `headerRefinement` | `headerRefinementMixed` | `sharedRefinement` |
| [35](../lean/properties/ui/unit35-paged-card/Unit35/Proofs.lean) | — | `sessionDeclarationExecution` | — | `sessionDeclaration` | `sessionDeclarationMixed` | — |
| [36](../lean/properties/ui/unit36-paged-unknown/Unit36/Proofs.lean) | — | `sessionPageHeadsExecution` | — | `sessionPageHeads` | `sessionPageHeadsMixed` | `sharedRefinement` |
| [37](../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean) | — | `sessionIdentityExecution` | — | `sessionIdentity` | `sessionIdentityMixed` | — |
| [38](../lean/properties/recovery/unit38-job-host-crash/Unit38/Proofs.lean) | — | `sessionJobBufferExecution` | — | `sessionJobBuffer` | `sessionJobBufferMixed` | — |
| [39](../lean/properties/recovery/unit39-torn-result/Unit39/Proofs.lean) | `sessionJournalOffsetExecution` | — | — | `sessionJournalOffset` | `sessionJournalOffsetMixed` | — |
| [40](../lean/properties/recovery/unit40-job-follow/Unit40/Proofs.lean) | — | `sessionJobBufferExecution` | — | `sessionJobBuffer` | `sessionJobBufferMixed` | — |
| [41](../lean/properties/ui/unit41-live-pagination/Unit41/Proofs.lean) | `sessionBoundsExecution` | — | — | `sessionBounds` | `sessionBoundsMixed` | `sharedRefinement` |
| [42](../lean/properties/turns/unit42-manual-retry/Unit42/Proofs.lean) | `retryBufferExecution` | — | — | `retryBuffer` | `retryBufferMixed` | `sharedRefinement` |
| [43](../lean/properties/turns/unit43-external-stop/Unit43/Proofs.lean) | — | `sessionProcessExitExecution` | — | `sessionProcessExit` | `sessionProcessExitMixed` | `sharedRefinement` |
| [44](../lean/properties/isolation/unit44-ptc-budgets/Unit44/Proofs.lean) | — | `sessionDeadlinesExecution` | — | `sessionDeadlines` | `sessionDeadlinesMixed` | — |
| [45](../lean/properties/delivery/unit45-large-delivery/Unit45/Proofs.lean) | `sessionResponseSizeExecution` | — | — | `sessionResponseSize` | `sessionResponseSizeMixed` | `sharedRefinement` |
| [46](../lean/properties/turns/unit46-stop-crash-redelivery/Unit46/Proofs.lean) | `receiptAcrossSession` | — | — | `durableReceipt` | `durableReceiptMixed` | `sharedRefinement` |
| [47](../lean/properties/delivery/unit47-helper-delivery/Unit47/Proofs.lean) | — | `sessionHelperExecution` | — | `sessionHelper` | `sessionHelperMixed` | `sharedRefinement` |
| [48](../lean/properties/delivery/unit48-desktop-handoff/Unit48/Proofs.lean) | — | `sessionReceiptExecution` | — | `sessionReceipt` | `sessionReceiptMixed` | — |
| [49](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean) | `contractGuardsExecution` | `sessionBindingExecution` | — | `sessionBinding`、`contractGuards` | `sessionBindingMixed`、`contractGuardsMixed` | `sharedRefinement` |
| [50](../lean/properties/isolation/unit50-ptc-network/Unit50/Proofs.lean) | — | `sessionProxyExecution` | — | `sessionProxy` | `sessionProxyMixed` | `sharedRefinement` |
| [51](../lean/properties/isolation/unit51-ptc-admission/Unit51/Proofs.lean) | — | `sessionLimitsExecution` | — | `sessionLimits` | `sessionLimitsMixed` | — |
| [52](../lean/properties/approval/unit52-ptc-child-consent/Unit52/Proofs.lean) | — | `sessionFieldExecution` | — | `sessionField` | `sessionFieldMixed` | — |
| [side-lookup](../lean/properties/gate/side-lookup/Side/Proofs.lean) | — | `sessionDefinitionExecution`、`captureLifetimeExecution` | — | `sessionDefinition`、`captureLifetime` | `sessionDefinitionMixed`、`captureLifetimeMixed` | `sharedRefinement` |

以下 58 条定理从任意起始 Host 和任意长度的路由输入推出原生会话的读值。50 条组件替换定理在所有使用公开视图的 Host 客户端中保持整个 Host 状态。其中 8 条另给出了固定的原生解码以及独立重放具体组件的等式。

| 工程 | 任意 Host 输入重放 | 组件在 Host 中的替换 | 固定原生输入的具体组件重放 |
| --- | --- | --- | --- |
| 1 | `sessionFieldInHost` | `guardHistoryRefinementInHost` | `guardHistoryRefinementNative` |
| 2 | `sessionFieldInHost` | `snapshotLifetimeRefinementInHost` | — |
| 3 | `sessionBindingInHost`、`nestedPolicyInHost`、`bindingLifetimeInHost` | — | — |
| 4 | `registryAdmissionInHost` | — | — |
| 5 | `answerInputsInHost` | `sharedRefinementInHost`、`systemRefinementInHost` | — |
| 6 | `sessionLaunchInHost` | `launchRefinementInHost` | — |
| 7 | `sessionWriteGrantInHost` | `grantRefinementInHost` | — |
| 8 | — | — | — |
| 9 | `sessionFieldInHost` | `panelRefinementInHost` | `panelRefinementNative` |
| 10 | `sessionFieldInHost` | `watchRefinementInHost` | — |
| 11 | `sessionFieldInHost`、`reviewAcrossReloadInHost` | `generationRefinementInHost` | `generationRefinementNative` |
| 12 | `providerRegistrationInHost` | `availabilityRefinementInHost` | — |
| 13 | `durableReceiptInHost` | `receiptRefinementInHost` | `receiptRefinementNative` |
| 14 | `claimInputsInHost` | `claimsRefinementInHost`、`systemRefinementInHost` | — |
| 15 | `sessionWindowInHost` | `firstReplyRefinementInHost`、`generationRefinementInHost` | — |
| 16 | `sessionFieldInHost` | `dispatchRefinementInHost` | — |
| 17 | `reviewBeforeStopInHost` | `outputRefinementInHost` | — |
| 18 | `sessionFieldInHost` | `streamRefinementInHost` | `streamRefinementNative` |
| 19 | `sessionJobBufferInHost` | `jobFeedRefinementInHost` | — |
| 20 | `sessionNextRowInHost` | `streamCursorRefinementInHost` | — |
| 21 | `claimInputsInHost` | `claimsRefinementInHost`、`systemRefinementInHost`、`journalRefinementInHost` | — |
| 22 | `manifestProjectionInHost` | `deliveryRefinementInHost` | — |
| 23 | `coldDeliveryRefinementInHost` | — | — |
| 24 | `sessionPeerReceiptInHost` | `replyKeyRefinementInHost` | — |
| 25 | `responseRefinementInHost` | — | — |
| 26 | `sessionParentsInHost` | `nestedTokenRefinementInHost` | — |
| 27 | `sessionParentsInHost` | `pathRefinementInHost`、`deliveryRefinementInHost` | — |
| 28 | `sessionSlotResultInHost` | `siblingMailboxRefinementInHost`、`parentMailboxRefinementInHost` | — |
| 29 | `completionInputsInHost` | `systemRefinementInHost` | — |
| 30 | `occurrenceRefinementInHost`、`staleRefinementInHost` | — | — |
| 31 | `sessionWriterInHost` | `outstandingRefinementInHost` | — |
| 32 | `sessionClosedLogInHost` | `readbackRefinementInHost` | — |
| 33 | `sessionRecoveredResultInHost` | `coldResultRefinementInHost` | — |
| 34 | `headerRefinementInHost` | — | — |
| 35 | `sessionDeclarationInHost` | `pagedHeadRefinementInHost` | — |
| 36 | `sessionPageHeadsInHost` | `unknownWindowRefinementInHost` | — |
| 37 | `sessionIdentityInHost` | — | — |
| 38 | `sessionJobBufferInHost` | `bufferRefinementInHost` | — |
| 39 | `sessionJournalOffsetInHost` | `committedLinesRefinementInHost`、`physicalCursorRefinementInHost` | `physicalCursorRefinementNative` |
| 40 | `sessionJobBufferInHost` | `ringEndRefinementInHost` | — |
| 41 | `sessionBoundsInHost` | `boundsRefinementInHost` | `boundsRefinementNative` |
| 42 | `retryBufferInHost` | `terminalRefinementInHost` | — |
| 43 | `sessionProcessExitInHost` | `drainRefinementInHost` | — |
| 44 | `sessionDeadlinesInHost` | `callbackDeadlineRefinementInHost` | — |
| 45 | `sessionResponseSizeInHost` | `sizeRefinementInHost` | `sizeRefinementNative` |
| 46 | `durableReceiptInHost` | `redeliveryRefinementInHost` | — |
| 47 | `sessionHelperInHost` | `sourceRefinementInHost` | — |
| 48 | `sessionReceiptInHost` | `handoffReceiptRefinementInHost` | — |
| 49 | `sessionBindingInHost`、`contractGuardsInHost` | — | — |
| 50 | `sessionProxyInHost` | — | — |
| 51 | `sessionLimitsInHost` | `reservationRefinementInHost` | — |
| 52 | `sessionFieldInHost` | `consentRefinementInHost` | — |
| side-lookup | `sessionDefinitionInHost`、`captureLifetimeInHost` | — | — |

<!-- session-coverage:end -->

### 完整事件序列与生命周期

- **Runner 和端口。** 单元 8 直接投影完整会话的端口策略。对于 runner，`runnerChange` 读取事件前的调用存活状态，决定是否向独立的启动状态机送入该事件；解码器不读 runner 阶段。对任意起始状态和任意会话后缀，折叠结果等于 `services.launch k`。未声明调用的单次 begin 不会改变 idle。[单元 8](../lean/properties/isolation/unit8-network-isolation/Unit8/Proofs.lean)
- **PTC 和资源。** `tokens_after_trace` 对完整会话事件集成立。单元 27 从最后一次获准进入取 token、从前一次进入或边界输入取父 token、从声明位置取根 ID；`stopped_entry_absent_after_reuse` 证明停止后的旧位置始终读不到活跃入口。这个观测量跟踪进入事件，完整的 JavaScript 返回栈不在该模型内。[单元 27](../lean/properties/agents/unit27-concurrent-lineage/Unit27/Proofs.lean) 声明过的调用停止后，无须存在审批记录，经过任意跨会话后缀仍不能重新取得 token、登记 reservation 或取得逐层授权。停止和冷恢复清空运行期 token 与预留并关闭 consent。已落下的 peer 回执和匹配的持久结果保留可读。UI 分页和已启动后台任务的输出继续按照各自的事件处理。[交错定理](../lean/model/Model/SessionInterleavings.lean) · [跨会话归纳](../lean/model/Model/RetiredCall.lean)
- **审批与结果。** `peerReply` 接收网关已认证的身份与答复能力，再核对调用是否存活、对应审批是否待决、签发 peer 是否匹配。成功时同一步写入决定和回执，重提保持原状态。`durableResult` 为已结算的调用索引第一条匹配的持久记录，核对轮、步、调用 ID、失败标志和归一化结果。日志读取和来源序号的合法性另见单元 31–36。[准入条件](../lean/model/Model/Session.lean)
- **部署参数。** `configuredHost` 在初态按会话和调用位置提供 consent 层级序列、并发上限、字节上限与签发 peer。默认夹具使用两层。回归使用三个不同层级、两个预留和五字节总预算，同时覆盖缺一层同意、超额申请、重复答复和重启后的迟到事件。这里的定理描述 Lean 模型；各部署的真实运行范围见后文。[配置与回归](../lean/model/Model/SessionInterleavings.lean)


| 规格 | 共享模型现在能推出什么 | 适用范围与实现对照 |
| --- | --- | --- |
| 受限执行、网络和文件交付 | 会话记录调用位置、启动阶段、启动时取得的可写根、实时端口策略、代理对应的目标、两种文件后端、清单及逐请求快照。已停止的待批调用在任意 Host 后缀之后都不能再经该调用写文件或转发请求；有效审批下的合法写入可以经清单和版本 URL 读回。 | 适用于显式部署的受限命令和 TCP 代理，传入已解析的根与相对路径。已经分派给操作系统的操作及外部文件替换是环境事件。每个并发请求分配独立响应句柄。实测及其范围见下方部署回归。[服务状态](../lean/model/Model/Services.lean) · [跨域定理](../lean/model/Model/ServiceLaws.lean) · [文件差分](../evidence/shared/compare-session-files.mjs) |
| 系统与会话日志的关系 | `journal_projects_to_system` 证明，从任意已登记的 Host 状态出发，逐会话路由操作再投影，和旧系统处理相同答复、停止、完成、领取事件得到相同的完整状态。两个调用可在不同会话使用相同 ID。 | 每个受观察的调用键在窗口内选定一个调用位置，各审批 ID 在同一会话内可区分；队列观察一个指定会话。创建、重启及文件传输属于完整 Host 的事件集。60 条真实 Host 停止录制另见下表。[精化与任意序列定理](../lean/model/Model/JournalSystem.lean) |
| #1 同批重复 ID | 原版批次声明、随后任意排列的结果事件都写入同一会话日志。单元 31 证明，原版回读成功当且仅当 ID 唯一，开启准入检查后总能回读。被拒批次保留已建模的调用历史和会话状态，零条新增分派。 | 该定理从空批次历史开始，完成顺序是相应调用的排列；拒批保持状态的定理允许任意前缀。真实 Host 另写一条 `assistant/attempt` 并以 `INVALID_RESPONSE` 结束轮次，这两项由单元 31 的拒批判据核对。生产读取器的 1,600 组差分和 Chrome 的重复批次用例见单元 31。[写入策略](../lean/model/Model/SessionExecution.lean) · [读取与结算](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean) |
| 取消后迟到的答复或工具结果 | 一次停止同时结算待批审批并将运行中的子调用转入停止流程。对任意后续答复、领取、停止和完成事件序列，审批始终为 cancelled，父通知的观测值只能是空，或不含结果的 aborted 通知。证明将子调用不变量沿精化投回组合状态。 | 前提为同一个会话与调用组合键，停止前正在运行且待批。模型允许兄弟调用的事件交错，期间没有为该键新建生命周期。真实 Web Host 的联合录制核对审批与子调用。队列另有独立录制。原键投影沿用该生命周期的前提；支持复用的联合证明见下文。[组合证明](../lean/model/Model/System.lean) · [单元 29 的父通知定理](../lean/properties/agents/unit29-sibling-cancel/Unit29/Proofs.lean) |
| #2 已领取的请求在冷恢复时丢失 | 原策略在“受理、领取、重启、重发”后仍保留去重信息，队列与用户日志都找不到原消息。修复策略对任意后续重试、领取、落盘和重启，都能在队列、未落盘的领取记录或用户历史中定位原 requestId 和 messageId。 | 共享证明跟踪单个请求。多消息在步／轮边界的领取顺序另由队列精化覆盖。下表的恢复录制比较两项 ID 与落盘状态；真实杀进程另见单元 21。[单请求状态机](../lean/model/Model/Recovery.lean) · [单元 21 的具体日志投影](../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean) |
| #4 两次复用 callId 的卡片 | 原策略把后一次结果写进第一张卡。按轮次、步骤和 callId 定位后，两张卡各保留自己的结果；其他调用的更新序列保持该卡不变。单元 30 将定理接到跨轮的取消与成功，31 接到同轮分步的两个结果。 | 同一会话中的两个不同调用位置，均有声明和结果。生产组件录制检查每个完整调用后的界面行；实时显示与刷新由 Chrome 用例覆盖。同批重复 ID 的拒绝和分页缺帧有各自的规格。[卡片状态机](../lean/model/Model/Cards.lean) · [跨轮](../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean) · [分步](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean) |
| #5 校验、执行与审计 | 会话从声明和可信扩展在工具体前后的字段赋值，推导可选的工具体入口与结果观察者所见字段。原策略允许与声明不一致，冻结策略对任意赋值序列都满足绑定判据。单元 4 将会话观测投到同一组 judge 字段并证明绑定失败必被拒绝。 | `canEnter` 是给定工具视图、参数检查及继续执行的输入。模型涵盖顶层名字和参数替换；这里只观察已到达结果观察者的调用。真实扩展的各阶段结果见单元 4。修复版的会话分派采用冻结策略。真实插件异常和工具返回值由单元 4 的两版 256 组证书单独核对。Issue #2 的身份字段全链路范围单列。[会话执行](../lean/model/Model/SessionExecution.lean) · [单元判据](../lean/properties/gate/unit4-args/Unit4/Proofs.lean) |

会话内每个调用实例按 `(turn, step, callId)` 寻址，跨会话由 `hostJournal` 路由。旧窗口答复仍携带原审批 ID。`stale_suffix_preserves_new_occurrence` 允许答复、结果及完成事件按任意顺序迟到，只要求新旧调用位置不同且审批 ID 不同。单批准入通过后才分配调用位置。对已停止的旧位置，`stopped_occurrence_survives_reuse` 允许完整 Host 事件任意交错，包括为新轮次或新步骤分配相同公开 ID，以及重启。旧审批和旧卡结果持续取消，父通知只能为空或 aborted。[停止与复用定理](../lean/model/Model/RetiredCall.lean)[会话语义](../lean/model/Model/Session.lean)

| 共享会话中的结论 | 精化与实测范围 |
| --- | --- |
| #3 与 #6 | 对任意缺启动和结果的调用及其待批请求，同一次 restart 从声明恢复卡头，结果为未启动，审批按原 ID 取消。已有决定保留，重复冷恢复整个状态幂等。34 将共享头部与实际声明查找、合成结果关联，23 将决定投影到已寻址的答复。 |
| #7 | 打开后替换路径，快照发送原字节；分开读取可以用原版本返回替换后的字节。25 的完整 Host 投影允许其他会话事件交错。模型输入是已获授权的单文件、已解析的字节和摘要函数。HTTP、撤销与真实文件操作的证据见单元 25。 |
| PTC 调用树 | 每次新建时核对同一个会话中的直接父节点；对任意有限的新建路径归纳，证明叶节点记录自己的父节点并保留原根。已有位置不能重新分配。普通 Native 和标准单层 PTC 的身份测试沿用单元 4 的范围；单元 27 的四条真实 Chrome 回归覆盖普通调用、单层 PTC、显式组合到第三和第四层。若指定每层都须批准，Lean 对任意长度证明缺一层即无法写入。该策略的实测边界见单元 52。 |

| 录制来源（零补丁与修复版分别运行） | 输入与观测位置 | 本轮 smh 回放 |
| --- | --- | --- |
| 真实 Web Host、本地子 agent、Native 工具、审批与父通知 | 在人工批准或拒绝、工具排空的前后插入 0–3 次停止。另有先停止、后排空、再收到迟到批准的序列，以及进入测试前默认策略已拒绝的序列。 | 每边 60 条、255 个检查点。两版逐步一致。核对原审批 ID 的决定、子调用停止或完成、父通知的发送方及返回值。此前 9 种时序另用全新 Host 复跑过三遍。[Host 驱动](../evidence/shared/system-stop.e2e.ts) |
| 已发布 job 与发起调用停止 | 在上述 Web 测试的停止前、停止后、空输出后、有效输出后、job 自行完成后及再次追加后，读取工具自身的 AbortSignal、同一 job ID 的状态和缓冲；额外核对 owner 及取消回调次数。 | 每版各 1 条独立录制、6 帧。两版均从 running 进入 completed，取消回调 0 次，只有运行中非空的一块进入缓冲。回放入口 `detached-job` 读取会话模型的实际 job 状态。[定理](../lean/model/Model/FullSession.lean) · [录制](../evidence/shared/system-stop.e2e.ts) |
| 单元 5，SDK transport 和会话日志 | 两条待批请求的会话、位置、答复、取消及交错。每次操作后按两个组合键读取完整决定列表 | 576 条序列，2,304 个检查点，4,608 份按键观测一致 |
| 单元 14，生产 `ReactLoopInbox` | 两队列各 0–3 条消息，枚举长度 0–4 的步／轮边界序列。逐次核对领取批次及剩余队列顺序 | 496 条序列，1,568 个检查点一致 |
| 单元 21，生产命令控制器、inbox 投影及 `openTurnClosers` | 步和轮两种目标 × 入队、领取、写入用户消息三种切点 × 连续重启 1–4 次。枚举每次重启前是否用原 ID 重提，最后再重提一次。 | 每边 180 条、1,422 个检查点。恢复修复恰在已领取且未写入的 60 条上可区分；比较每次回执、新增日志、队列及用户历史里的原请求和消息 ID。[录制](../evidence/shared/record-inbox-recovery.mjs) |
| 单元 30、31，生产聊天卡片组装器 | 两次或三次调用，枚举 ID 的相等关系、相邻步骤是否跨轮及各次成功或失败，包含首尾复用而中间使用不同 ID。每个完整调用后重建窗口，读取可见卡片的顺序、归属、状态和值 | 每边 176 条序列，512 个检查点。两版恰在 136 条复用 ID 的序列上出现差异 |
| 同一份生产日志的队列、审批和工具结果 | 枚举提交、领取、用户消息落盘与两种工具启动／审批顺序的各级前缀之间所有保持内部顺序的交错，区分两种投递目标，再重启 1–3 次。 | 每边 1,416 条、10,704 个检查点。两版恰在 630 条上有差异，逐帧核对只有需恢复的队列与待补的审批决定字段发生变化。[录制](../evidence/shared/record-session-cut.mjs) |
| 冷恢复卡头 | 两组工具名、参数，各取已声明、已启动两种切点。每次声明、启动、两次关闭后用真实聊天组装器重建完整窗口 | 每边 4 条、14 个检查点。缺启动的 2 条，原版缺名字和参数，修复版取自本次声明；有启动的 2 条一致。[录制](../evidence/ui/unit35-paged-card/compare-windows.mjs) |

八组各在零补丁 `2e39e70` 和补丁序列上产生 2,909 条序列、16,785 个检查点。对含动态生成 ID 的两组，先用每次运行的实际 ID 检查消息和通知，再归一化分配值跨版本对照。原版与修复版均要通过各自的 Lean 策略，驱动另核对实际输出发生差异的精确集合。联合冷恢复枚举日志来源间的交错，输入是合成的历史前缀，观测来自生产投影和 closer 使用的同一份内存日志；杀进程另见单元 21、23、34。Host 停止样本在操作结束时读取，审批和停止两个内部动作的原子性不在观测范围内。[双基线驱动](../evidence/shared/check-recorded-cases.py) · [Lean 回放入口](../lean/model/Replay.lean)

### 受限执行与文件服务的部署回归

下表分别列出生产 Host／组件、真实文件系统及回环 TCP 的证据。`check.sh` 包含 1,408 条 HTTP 文件差分、两套各 720 条的文件与 TCP 时序、单元 7 的 24 条权限序列。macOS 还运行单元 8 的 80 条 Seatbelt 配置。单元 6 的 21 条故障与正对照用例有单独入口。

在单文件服务部署中，目录项和已持有描述符各自指向 inode。替换路径分配新 inode，原地覆写只改当前目录项的 inode。TCP 写入将字节加入队列，读操作按给定长度取前缀，FIN 与读端 EOF 分开。`process_after_boundary` 对所有有限的 Host 和操作系统交错，证明处理后的进程状态等于仅重放真正获准的操作。`boundary_conserves_bytes` 对任意字节与读取长度证明“成功发送 = 已读前缀 ++ 待读后缀”。`inode_survives` 量化任意旧 inode；`restricted_launch_requires_order` 量化任意长启动输入，证明到达命令阶段前必经 begin、prepared、started。这个配置假定一个持续存在的普通文件和一条可靠、已建立的单向连接。[Lean 定理](../lean/model/Model/ProcessIO.lean)

单元 1 对守卫数至多为三的任意 `GateInput` 证明它属于枚举域。实测覆盖 21,000 个输入，每项采集是否执行、是否询问、调用守卫数及四个错误字段。证书用 Lean 内核的 `decide` 穷举观测表，证明七个字段与 `.late` 策略在整个域上相等。[覆盖与枚举证明](../evidence/shared/Unit1Certificate.lean) · [TypeScript 录制与证书构造](../evidence/shared/gate_certificate.py)

单元 7、8 的实测先独立完成，再把每个输入对应的实际输出写为 Lean 全函数的一支。内核对输入类型逐构造子分情况，证明该函数与单元的 `semantics` 对所有输入相等。缺一组配置会导致函数匹配不完备；改动一个服务端连接数会导致等式证明失败。两条反向检查纳入 macOS 的 `check.sh`。这个全称命题覆盖本次观察表和列出的有限配置。任意其他部署的行为与 TypeScript 的一般语义仍需独立论证。[全域证书](../evidence/shared/check-kernel-recordings.py)

文件回放只收到原始字节和请求 URL 中的版本。Lean 自行处理 SHA-256 填充、消息扩展、64 轮压缩及十六进制输出。空串和 `abc` 有固定标准向量；生产路由对照含 UTF-8、二进制、55/56、63/64、119/120、127/128 字节及多块文件，同时覆盖容量和版本判定顺序。[Lean 实现](../lean/model/Model/Sha256.lean) · [SHA-256 规范](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)

对任意摘要函数的符号结论另由 `revoke_and_replace` 证明：模型中一次获准的打开取得旧字节后，文件替换并撤销授权会使新请求被拒；重新授权后，旧 URL 会重定向到新摘要，先前打开的句柄仍读旧字节。[回放输入](../lean/model/Model/ServiceReplay.lean) · [符号定理](../lean/model/Model/ServiceLaws.lean)

| 路径 | 同一组输入下观察到的结果 |
| --- | --- |
| 两个工作区的文件读取与生产 HTTP 处理器 | 1,408 条，5,632 个观测全部一致。改变读取方、被替换的工作区、替换在打开前还是打开后、URL 版本和字节上限。分别核对首次打开状态、保留响应的实际字节、再次打开状态及新响应字节。[对照脚本](../evidence/shared/compare-session-files.mjs) |
| Bash 准备或启动沙箱失败 | smh 枚举 27 个输入：三种模式 × 三种故障 × 三种命令入口。显式全权限是正对照，受限模式覆盖准备失败、找不到 runner 和 runner 拒绝；每例都检查实际命令标记。模型与独立 judge 在原版和修复版上全部一致。[探针](../evidence/isolation/unit6-sandbox-failure/probe.ts) · [smh 配置](../evidence/isolation/unit6-sandbox-failure/smh.json) |
| 文件服务进程、发送队列与显式分段读取 | 另有 720 种顺序、4,320 个检查点。分别从真实发送端与接收端核对全部字节，在 FIN 后用不消费字节的 peek 检查 EOF，要求出现部分交付及 FIN 后仍有未读数据两个见证。实际读取屏障以发送方已成功写入的长度为上界。[进程差分](../evidence/shared/compare-process-io.py) |
| 真实文件描述符与已建立的回环 TCP 连接 | 使用含零字节和无效 UTF-8 的原始字节串。六个操作各执行一次，穷举 720 种顺序、4,320 个检查点。核对原描述符与当前路径的设备号和 inode 关系、两处的实际内容、已复制快照、对端累计字节及 EOF。发送方半关闭后再次写入检查 Node 写回错误及对端状态。该测试用普通文件和回环 TCP；Seatbelt 的连接准入独立实测。[模型](../lean/model/Model/DescriptorIO.lean) · [系统差分](../evidence/shared/compare-descriptors.mjs) |
| 会话写权限与撤销 | 全部 24 种配置与 Lean 一致，含授权重叠、撤销与会话重建。逐次用实际写入和磁盘读回核对路径权限及先前解析的策略。[探针与范围](history/isolation/unit7-session-isolation.md) |
| macOS Seatbelt 与两个回环端口 | 全部 80 种配置与 Lean 一致。允许表有四种取值，覆盖 IPv4/IPv6、前台/后台、两种受限模式、显式覆盖、全权限及不可用的 runner。每例先从宿主连接两个服务作正对照，再核对工具入口、客户端结果和服务端收到的标记。[部署与探针](../evidence/isolation/unit8-network-isolation/probe.ts) |
| Node PTC 经固定资源代理读取本机目的服务 | 单独选取 `approved`，真实 worker 经过两跳并收到目的服务的随机标记。其余两种路由沿用单元报告的独立实测。[部署与断言](../evidence/isolation/unit50-ptc-network/ptc-network.spec.ts) |

**跨单元类型核对。** 同一版 smh 的跨单元重名类型提示从 41 组降至 0 组，当时的重复字段提示从 39 组降至 29 组。下节记录这 29 组的复核结果。两类提示按名字和结构统计，不能衡量证明覆盖率。

| 原来重名的例子 | 处理及适用范围 |
| --- | --- |
| `Status` | SDK 决定、调用门控和恢复日志共用批准、拒绝、取消三种决定。门控和日志另可表示服务不可用，待批用 `none` 表示。单元 9 的 Web 状态还跟踪工具是否执行，19 的后台任务还可被终止，两者保留各自的状态机。 |
| `WebOp`、`CallObservation`、`Snapshot` | 10、11、12、16 共享按槽位发起和批准工具调用的事件，各自声明可用槽位和特有事件。切换模式、重载插件、移除工具和审核故障仍由对应单元解释。10、11、12 共用执行结果字段，5、9 共用双请求快照。 |
| `Identity`、`Visit`、`Key`、`Audit`、`Card` | 26、37、49 共用工具执行身份。5、28、29 共用会话与调用组合键，29、30 的审计行保留各自的键精度。30、31 共用卡片展示字段，跨轮及同轮分步仍按各自的调用位置匹配。35、36 共用三段分页窗口的数据结构。 |
| `Variant`、`Endpoint`、`Principal`、`Job`、`Action` | 1、3 共用工具查找时机，8、50 共用端点，24、25 共用所有者与读者的角色，19、25 共用任务输出字段，33、34 共用分派和追加结果的恢复操作。端点的地址类型、任务状态和调用数据由各规格给定。 |
| `Input`、`Output`、`Observation`、`Scenario`、`Trace` 等 | 对表达不同协议的类型按用途命名。例如卡片分页轨迹与后台任务崩溃轨迹仍有各自的输入和判据。事件序列精化见下方索引。 |

共享类型及其使用点见[基础状态](../lean/model/Model/Core.lean)、[组件类型](../lean/model/Model/Types.lean)和[卡片模型](../lean/model/Model/Cards.lean)。`stop_twice` 证明同键连续停止两次等于停止一次。`stop_after_settlement` 证明已有审批决定且子调用已成功或中止时，再停止会保持整个组合状态。[停止定理](../lean/model/Model/System.lean)

### 29 组重复字段的语义核对

同一版 smh 在类型整理前报告 29 组，现在报告 4 组，分别是 `mode : String`、`text : String`、`value : String` 和 `code : String`。smh 以“至少三个单元出现同名同型字段”为阈值，使用共享类型的字段会跳过。下表也列出退出提示后仍保留局部含义的字段。

**身份字段。** 六种 ID 按所指对象区分。原始字符串必须显式构造成指定种类的 ID。六个从字符串隐式赋值的检查和三十个跨 ID 域赋值检查都由编译器拒绝。`identifier_json_roundtrip` 对任意种类和字符串证明编码后解码得到原值，线上字段仍是单个 JSON 字符串。上游在会话、审批、工具调用和任务接口中也分别声明了这些身份。[Lean 标识类型及定理](../lean/model/Model/Identifiers.lean) · [TypeScript 会话与审批](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/types.ts) · [工具调用 ID](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/llm/llm/src/brand.ts) · [任务 ID](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/jobs/jobs/src/brand.ts)

| 原字段 | TypeScript 里的对象与作用域 | Lean 中的处理和单元 |
| --- | --- | --- |
| `callId` | 一次工具调用携带的公开 ID。同一值可以出现在兄弟会话、后续轮次或同轮的后续步骤。 | 4、22、26、27、28、30、39、49 使用 `ToolCallId`。5、28、29 的待批或运行中调用按 `(SessionId, ToolCallId)` 区分；30、31 的会话内卡片另用轮次与步骤定位。31、34 的来源边还指向日志序号。[调用键](../lean/model/Model/Core.lean) · [卡片与来源边](../lean/model/Model/Cards.lean) |
| `session` | 承载调用、消息或文件交付的会话。22 需要同时知道轮次才能找回交付记录，13 还需要提交请求号才能判定重试。 | 13、22、26、27、28、30、37、49 使用 `SessionId`。父子会话及通知发送方同用这个类型。28 的 `child`、29 的 `session` 和 SDK 的 `sessionId` 保留各自的 JSON 字段名。插件访问中的 `agent` 和 `toolSet` 是实例引用的编号，另行比较。[共享观测类型](../lean/model/Model/Types.lean) |
| `id` | 4、12、19 的批次结果、26、31、34、37 的探针或日志行标识工具调用；23 的 asked/decided 标识一次审批；25、38 标识已注册的后台任务。 | 前者用 `ToolCallId`，审批用 `ApprovalId`，任务用 `JobId`。19 同时检查工具结果归属与任务注册、读取、结束，两个域在同一个模型里也不能混用。[并行工具与任务](../lean/properties/recovery/unit19-tool-job-results/Unit19/Proofs.lean) · [审批审计](../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean) |
| `root`、相关的 `requestId` / `messageId` | 4、27、49 的根 ID 指向调用树根部的工具调用；26 的日志还可记录父调用 ID。49 的父 token 标识运行中的引用。13、21、42 的 prompt RPC 以请求 ID 去重，21 的消息 ID 跟踪原消息。 | 根与父**调用 ID**使用 `ToolCallId`，父 token 保留引用编号。提交用 `PromptRequestId`，消息用 `MessageId`；37、49 的审批请求 ID 使用 `ApprovalId`。这些选择不要求不同域的字符串值彼此不同。[提交去重](../lean/properties/turns/unit13-prompt-dedup/Unit13/Proofs.lean) · [恢复双 ID](../lean/model/Model/Recovery.lean) |

**其余原始提示。** 表中单元号对应整理前的扫描。两个同名的 `calls`、两个 `code` 按原始字段类型分别核对。

| 原字段 | 适用单元和处理理由 |
| --- | --- |
| `name`；`turn` | 4、26、27、31、49 的工具名共用 `ToolName`；14、22、30、31、34 的会话内轮号共用 `TurnNumber`。同名工具可重复执行，同号轮次可出现在不同会话。 |
| `seq`、`sources`、`lastSeq`；`next` | 20、31、33、34、36、37、39 的相关位置共用 `JournalSeq`。来源列表指向同一会话的事件；崩溃截点记录当时最后的序号。20、34 的下一日志位置也用它，40 的 `next` 是输出环的绝对 UTF-8 字节偏移。 |
| `calls : List LoggedCall`、`before : List LoggedResult`、`terminal`、`newEffects` | 31–36 从共享卡片模型读取同一调用行和结果行。33、34、36 共用 `ToolCrashObservation`，记录已启动调用、崩溃前已落盘的结果、最后序号、终态与新 Host 的效果。36 的分页窗口仍只含该页可见的调用。[共享记录结构](../lean/model/Model/Cards.lean) |
| `failed`、`isError`、`code : Option String` | 16、19、26、28、31、37 的结果失败位共用 `ToolResultFailed`。3、4、side-lookup 共享 `ToolResultStatus`，保留独立失败位及可选错误码。3 的守卫拒绝可以没有错误码。[组件类型](../lean/model/Model/Types.lean) |
| `decisions`、`outcome`、`turnEnd` | 9、39、52 的决定列表和 37、49 的审批结果都是审批日志中的 outcome 文本。51 的 outcome 描述 PTC 协议或运行结果。12、29、43 的 turnEnd 均取自 `turn/end.reason.kind`。线上的开放文本使用语义别名，保留 judge 对异常字符串的检查。 |
| `cap`；`requests` | 40 的输出环、44 的 JSON 输出预算、45 的文件下载上限都以字节计，共用 `ByteCount`，各自的截断或拒绝规则保留。42、43 统计模型请求次数；8 统计受控服务收到的请求。 |
| `calls : List String`；`label` | 18 的调用和结果按工具调用 ID 关联，使用 `ToolCallId`。44、51 收集测试回调的标签。26 的输入 label 直接用作模拟会话 ID；29 的 label 选择兄弟调用，19 的 A/B 等标签对应任务夹具，真实任务身份另取注册返回的 `JobId`。 |
| `effects` | 14、21、43 都按顺序比较外部效果标记，复用 `EffectMarkers`。标记的来源和预期顺序由各单元决定；单独读取效果文件可以检验工具是否确实执行过。 |
| `mode : String`（保留） | 7 是文件访问策略，36 是分页加载顺序，38 是崩溃时的任务情景，44 是预算或超时情景。四者的合法值和对应操作不同。 |
| `text : String`（保留） | 14 是排队消息正文，19 是追加到任务输出的文字，28 是子调用结算内容，44 是预算计量的输入或输出文本。各单元按原样比较、追加或计算编码长度。 |
| `value : String`（保留） | 19、28、29 使用工具返回或通知中的业务值，40 保存输出环里的文本块。工具返回值可进入通知，单个文本块还带有字节位置。 |
| `code : String`（保留三处） | 7 取 `ok` 或文件系统拒绝码，8 记录网络实验的准入或运行结果，43 取工具错误码或成功哨兵 `success`。34 的合成失败行只记录工具错误码，已用 `ToolErrorCode`。 |

`JournalSeq`、`ByteCount` 等是 Lean 原有标量的透明别名。六种 ID 才具有编译期的域隔离。统一检查让每种 ID 分别赋给其余五种类型，30 个跨域方向与 6 个字符串隐式赋值都由 Lean 拒绝，同类赋值全部通过。另跑单元 19、31、33、34、36 的真实回归，分别通过 4、7、1、1、3 例，共 16/16，覆盖 Node PTC 后台任务、工具结果归属和冷恢复显示。[类型回归](../evidence/shared/check-lean-models.py)

插话冷恢复复核审计 54 个 Lean 工程的 5,517 个定理常量。共享模型占 1,397 个，53 个单元工程合计 4,120 个，均含 Lean 自动生成的定理。按当次 TypeScript 输出现场生成的有限域证书另行编译。传递公理限于 `propext`、`Classical.choice`、`Quot.sound`。上一轮同名类型整理另跑了四个审批单元的 22 条真实 Web 回放，以及单元 23、26、28、29、30、31、35、36 的 2、2、4、8、5、7、2、3 条回归，合计 55/55。单元 1 的 `late` 语义与 TypeScript 在全部 21,000 组输入上一致。此前 smh 升级期间的独立运行记录如下。

| 独立运行 | 结果 |
| --- | --- |
| 单元 1、2、3 的有限域 | 1 的 strict 基线 21,000 组，8,820 个已登记差异，新增 0 个。2 的 chain 归整后 89,063 组一致。3 的 late 7,488 组一致。 |
| 单元 4、5、6、7、8 | 4 的普通调用身份 16 组、5 的完整 SDK 观测 576 组、6 的故障与对照 21 例、7 的文件操作 24 组、8 的 Seatbelt 连接 80 组均通过。 |
| 单元 4 的生成变异 | 隔离的原版源码副本和身份输入域，检出 9/19。10 个存活中有 6 个运行到了变异位置，4 个未到达。其余变异组的续跑结果另列于下文。 |
| 系统回归 | 单元 14 的队列领取 6 例、21 的 Host 冷恢复 5 例、29 的兄弟取消 8 例、30 的跨轮唤醒 5 例，24/24 通过。其余 Web 套件的续跑结果见下文逐规格表末列。 |
| 历史回放反向检查 | 分别在已有审批记录和领取批次中额外插入一条决定或消息，两份改动过的观测均被 smh 检出。 |
| 源码追溯 | 7 份已有 `trace.json` 均可校验并生成 HTML。哈希沿用原始基线，可在带修复的工作树中识别位置移动。 |

<details>
<summary>展开 a85b42a 的 53 个工程精化基线（本轮新增的会话投影见上表）</summary>

| 单元 | 精化类型 | 与共享模型对应的行为 |
| --- | --- | --- |
| [1](../lean/properties/gate/unit1-gate/Unit1/Proofs.lean) | 函数、状态机 | 首个拒绝守卫的序号；逐个加入守卫，保留第一个拒绝的序号 |
| [2](../lean/properties/gate/unit2-visibility/Unit2/Proofs.lean) | 函数、状态机 | 工具名在当前允许和拒绝列表中的可见性；注册、撤销、取快照与关闭交错时的快照生命周期 |
| [3](../lean/properties/gate/unit3-ptc/Unit3/Proofs.lean) | 函数 | PTC 程序中可调用的工具绑定 |
| [4](../lean/properties/gate/unit4-args/Unit4/Proofs.lean) | 函数 | 按名字选中的工具定义能否接受给定参数；补充定理将会话中工具体、声明、结果观察者的名字和参数投到真实 judge 的字段 |
| [5](../lean/properties/approval/unit5-approval-binding/Unit5/Proofs.lean) | 状态机 × 2 | 将审批机以及组合系统投影到两条请求，逐组合键保留首个决定 |
| [6](../lean/properties/isolation/unit6-sandbox-failure/Unit6/Proofs.lean) | 函数、状态机 | 开始调用时是否直接启动原始命令；准备失败、runner 拒绝、取消及正常退出时的启动阶段 |
| [7](../lean/properties/isolation/unit7-session-isolation/Unit7/Proofs.lean) | 函数、状态机 | 工作区与额外授权根目录构成的可写范围；按所有者与句柄隔离变更，捕获快照不改变授权 |
| [8](../lean/properties/isolation/unit8-network-isolation/Unit8/Proofs.lean) | 函数 | 端点和端口共同决定连接许可 |
| [9](../lean/properties/approval/unit9-web-approval/Unit9/Proofs.lean) | 函数、状态机 | 实时连接上的待批请求能否答复；断线、重连及并发答复下的单槽可执行状态 |
| [10](../lean/properties/approval/unit10-auto-review-switch/Unit10/Proofs.lean) | 函数、状态机 | 按调用键更新审核记录时保留其他调用；窗口预设和单个调用在人工／自动审核切换时的状态 |
| [11](../lean/properties/approval/unit11-auto-review-reload/Unit11/Proofs.lean) | 函数、状态机 | 热重载场景中按调用键更新记录；卸载、重载和迟到审核间的注册代际 |
| [12](../lean/properties/gate/unit12-tool-removal/Unit12/Proofs.lean) | 函数、状态机 | 工具移除与轮次停用后的分派结果；移除单个工具和停用投影对各工具可分派性的影响 |
| [13](../lean/properties/turns/unit13-prompt-dedup/Unit13/Proofs.lean) | 函数、状态机 | 已记录的请求重发时返回 accepted；有效提交、领取、执行、移除后的回执 |
| [14](../lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean) | 函数、状态机 × 2 | 队列机和组合系统中的领取批次，以及任意步／轮边界后两队列的剩余内容 |
| [15](../lean/properties/approval/unit15-approval-recovery/Unit15/Proofs.lean) | 函数、状态机 × 2 | 首个审批决定追加审计，后续答复保留原审计；已送达的多次答复只保留第一个决定；重挂一个窗口时另一窗口的代际不变 |
| [16](../lean/properties/approval/unit16-auto-review-failure/Unit16/Proofs.lean) | 函数、状态机 | 待人工审核的调用何时可以分派；区分审核故障、转人工、拒绝、实际分派 |
| [17](../lean/properties/turns/unit17-stop-boundary/Unit17/Proofs.lean) | 函数、状态机 | 停止时取消待批，保留已作出的决定；停止前的可见文本及停止后的冻结 |
| [18](../lean/properties/turns/unit18-model-stream-retry/Unit18/Proofs.lean) | 函数、状态机 | 模型流结束时进入已提交批次的完整工具声明；流中断清空候选、重试重开、执行仅消耗已提交批次 |
| [19](../lean/properties/recovery/unit19-tool-job-results/Unit19/Proofs.lean) | 函数、状态机 | 按 job ID 更新登记项；按 job ID 投影可追加状态和完整输出 |
| [20](../lean/properties/recovery/unit20-result-stream-recovery/Unit20/Proofs.lean) | 函数、状态机 | 恢复时间线时选择已发布的日志行；按会话识别外来记录、重复记录、向前缺口及恢复快照 |
| [21](../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean) | 函数、状态机 × 3 | 恢复队列的领取及其组合投影；单请求日志的原版和修复版恢复策略 |
| [22](../lean/properties/delivery/unit22-file-delivery/Unit22/Proofs.lean) | 函数、状态机 | 读取已解析的本地来源当时的内容；按归属筛出成功交付，重启保留其记录 |
| [23](../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean) | 函数、状态机 | 关闭 Host 时待批转为取消，已有决定保留；按审批 ID 在多次关停及答复后投影原决定 |
| [24](../lean/properties/isolation/unit24-web-identity/Unit24/Proofs.lean) | 函数、状态机 | 所有者和读者能否查看已共享的时间线；按签发 peer、事件和答复权限接受首个匹配的批准 |
| [25](../lean/properties/isolation/unit25-revocation/Unit25/Proofs.lean) | 函数、状态机 × 3 | 读者的读取许可随有效授权变化；捕获字节、路径替换和重启；全事件与跨会话路由投影 |
| [26](../lean/properties/gate/unit26-call-identity/Unit26/Proofs.lean) | 函数、状态机 | 根 Native 调用的根 ID；连续派生时保留根并逐次更换父 token |
| [27](../lean/properties/agents/unit27-concurrent-lineage/Unit27/Proofs.lean) | 函数、状态机 × 2 | 同一父调用下按序号派生的 PTC 子调用 ID；任意有限 PTC 路径的直接父节点与根 ID；并发完成时按会话投递 |
| [28](../lean/properties/agents/unit28-sibling-agents/Unit28/Proofs.lean) | 函数、状态机 × 2 | 按一次子调用的组合键筛选所属结果；乱序接收时指定子调用的结果序列；父会话按实际抵达次序接收带原发送者的通知 |
| [29](../lean/properties/agents/unit29-sibling-cancel/Unit29/Proofs.lean) | 函数 × 3、状态机 | 从组合系统投影到子调用的停止和完成，且待批子调用取消后不能向父会话报告成功 |
| [30](../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean) | 函数 × 3、状态机 × 2 | 已中止的槽在更新轮次重新唤醒、完成终态、父通知；另有定理连接共享卡片状态机与跨轮显示；跨轮复用 ID 时一个调用位置的停止／完成；任意旧答复、结果及完成序列保留新位置的整行与新审批 |
| [31](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean) | 函数、状态机 | 调用实例由轮次、模型步骤和 callId 共同标识；另有定理连接共享卡片状态机与同轮分步显示；按声明和结果边折叠尚未完成的调用；会话批次处理任意完成顺序，原版读回当且仅当 ID 唯一，修复版总能读回 |
| [32](../lean/properties/recovery/unit32-call-restart/Unit32/Proofs.lean) | 函数、状态机 | 逐条回读轮次日志，遇到无效转移时失败；任意已读日志前缀与逐轮读取器，包括早先失败的前缀 |
| [33](../lean/properties/recovery/unit33-interrupted-step/Unit33/Proofs.lean) | 函数、状态机 | 已启动但结果缺失的调用恢复为未知，并关联原启动序号；已启动的单个调用在重复结算与重启后保留首个结果 |
| [34](../lean/properties/recovery/unit34-unstarted-step/Unit34/Proofs.lean) | 函数、状态机 | 缺启动与缺结果产生不同的恢复状态及来源序号；同次记录的首个启动、重复重启合成的结果及卡头 |
| [35](../lean/properties/ui/unit35-paged-card/Unit35/Proofs.lean) | 函数、状态机 | 分页卡头优先采用同次启动记录，再查同次声明；任意分页前缀的匹配声明 |
| [36](../lean/properties/ui/unit36-paged-unknown/Unit36/Proofs.lean) | 函数、状态机 | 未知结果卡头按开关决定是否回退到同次声明；分页到达时独立维护匹配启动与声明 |
| [37](../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean) | 函数 | 审批授予与工具体身份相等的绑定判据 |
| [38](../lean/properties/recovery/unit38-job-host-crash/Unit38/Proofs.lean) | 函数、状态机 | 跟随指定 job ID 时是否能读到易失输出缓冲；按运行、结算、重启跟随任务输出 |
| [39](../lean/properties/recovery/unit39-torn-result/Unit39/Proofs.lean) | 函数、状态机 × 2 | 冷恢复优先保留已落盘结果；任意字节前缀的已提交行数；物理游标也对未提交的字节计数 |
| [40](../lean/properties/recovery/unit40-job-follow/Unit40/Proofs.lean) | 函数、状态机 | 从请求偏移与缓冲最早偏移推导起读位置和丢失标记；整块淘汰后环尾的绝对 UTF-8 字节位置 |
| [41](../lean/properties/ui/unit41-live-pagination/Unit41/Proofs.lean) | 函数、状态机 | 实时补页只在连续时扩展窗口；前后分页与缺口下的半开序号区间 |
| [42](../lean/properties/turns/unit42-manual-retry/Unit42/Proofs.lean) | 函数、状态机 | 已经结算的轮次保留原终态；手动重试前按到达顺序保留首个终态 |
| [43](../lean/properties/turns/unit43-external-stop/Unit43/Proofs.lean) | 函数、状态机 | 外部工具体结束后才发布终态结果；退出前取消与退出后的发布状态 |
| [44](../lean/properties/isolation/unit44-ptc-budgets/Unit44/Proofs.lean) | 函数、状态机 | 输出保留长度受预算约束；截止后不再接受回调 |
| [45](../lean/properties/delivery/unit45-large-delivery/Unit45/Proofs.lean) | 函数、状态机 | 交付下载的字节上限，包括恰好等于上限；按任意分块累加字节，最终准入与整文件一致（模型性质） |
| [46](../lean/properties/turns/unit46-stop-crash-redelivery/Unit46/Proofs.lean) | 函数、状态机 | 重复投递后记录的受理次数；崩溃、停止与重新投递后的首次受理 |
| [47](../lean/properties/delivery/unit47-helper-delivery/Unit47/Proofs.lean) | 函数、状态机 | 本地／远端内容选择与远端连接可用性；本地文件、远端文件与连接变化时仍跟随所选来源 |
| [48](../lean/properties/delivery/unit48-desktop-handoff/Unit48/Proofs.lean) | 函数、状态机 | 桌面交付按原清单的槽位读取条目；只有已提供目标的匹配回执才完成交付 |
| [49](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean) | 函数 | 审批绑定要求完整调用身份相等，包括父 token 与根 ID |
| [50](../lean/properties/isolation/unit50-ptc-network/Unit50/Proofs.lean) | 函数 | 代理连接与目标资源的两级许可 |
| [51](../lean/properties/isolation/unit51-ptc-admission/Unit51/Proofs.lean) | 函数、状态机 | 并发回调的槽位与总字节上限；按回调 ID 记账，进入与释放受数量和字节预算约束 |
| [52](../lean/properties/approval/unit52-ptc-child-consent/Unit52/Proofs.lean) | 函数、状态机 | 写入权限要求父调用和子调用分别同意；忽略过早的子批准，按父、子次序消费决定 |
| [side-lookup](../lean/properties/gate/side-lookup/Side/Proofs.lean) | 函数 | 定义快照在进入工具体之前失效的前提 |

</details>

## smh 变异复跑对照

旧列来自 `67df033` 的逐变异报告，新列使用 `a2fdf59`。单元 1–3、side-lookup 和单元 4 普通身份组在 `2e39e70` 的隔离副本上实跑。按源文件、位置、替换前后文本和变异标签配对，再比较检出方式及存活项可达性。分数为检出数／有效变异数，等价项另列。分派区间、长序列和附加快照与主组有重叠，各行分数单独解释。

| 单元与变异组 | 输入与基线 | 上次 → 新版 | 新版结果及逐项对照 |
| --- | --- | --- | --- |
| [1 · 手写守卫](history/gate/unit1-gate.md) | 穷举 21,000 | 7/8 → 7/8 | 存活 1（到达 1，未到达 0）；逐个判定相同 |
| [1 · 全范围生成](history/gate/unit1-gate.md) | 穷举 21,000 | 33/60 → 33/60 | 存活 27（到达 20，未到达 4，未知 3）；逐个判定相同 |
| [1 · 分派区间生成](history/gate/unit1-gate.md) | 穷举 21,000；全范围的子集 | 10/19 → 10/19 | 存活 9（到达 9，未到达 0）；逐个判定相同 |
| [2 · 手写可见性](history/gate/unit2-visibility.md) | 穷举归整后 89,063 | 7/8 → 7/8 | 存活 1（到达 1，未到达 0）；逐个判定相同 |
| [2 · 全范围生成](history/gate/unit2-visibility.md) | 种子 2，8,000 输入归整为 7,356 | 39/48 → 39/48 | 存活 9（到达 6，未到达 3）；逐个判定相同 |
| [2 · 长序列专项](history/gate/unit2-visibility.md) | 种子 3，3,000 条 | 12/14 → 12/14 | 存活 2（到达 2，未到达 0）；逐个判定相同 |
| [side-lookup · 快照](history/gate/side-lookup.md) | 穷举 32；复用单元 2 的一个补丁 | 1/1 → 1/1 | 存活 0；逐个判定相同 |
| [3 · 手写 PTC](history/gate/unit3-ptc.md) | 穷举 7,488 | 7/8 → 7/8 | 存活 1（到达 1，未到达 0）；逐个判定相同 |
| [3 · 生成 PTC](history/gate/unit3-ptc.md) | 种子 4，2,000 条 | 15/27 → 15/27 | 存活 12（到达 9，未到达 3），另有 5 个以进程异常检出，等价 2；逐个判定相同 |
| [4 · 普通身份输入](history/gate/unit4-args.md) | 16 条普通 Native／PTC 调用 | 9/19 → 9/19 | 存活 10（到达 6，未到达 4）；逐个判定相同 |
| [4 · 原扩展点输入](history/gate/unit4-args.md) | 256 条，新版实跑在冻结修复版 | 4/19 → 4/19 | 存活 15（到达 11，未到达 4）；逐个判定相同 |
| [4 · 两字段冻结修复](history/gate/unit4-args.md) | 旧版 256 条，新版实跑修复后 256 条，另做只读属性对照 | fixes-known → fixes-known | 修复后 256/256 通过；旧版存档的 170 条原始观测交给新版 judge，仍拒绝 170/170。 |
| [4 · 去掉参数深冻结](history/gate/unit4-args.md) | 旧版 256 条扩展点输入，新版 1 条普通 echo 调用 | killed → killed | 生产 pre-execute 扩展点只读参数冻结状态。原实现通过，应用同一手写变异后检出。 |

单元 3 的有效变异中，10 个因输出不同被检出，5 个因被测进程异常被检出。第 649 行改变可枚举性的变异仍存活，且运行到了该行；同一行删除整个绑定的变异仍被检出。

单元 4 的 256 组扩展点输入单列基线。新版在已应用身份冻结修复的副本上，对原 19 个生成变异逐个重跑；排除修复新增的两行后，按原行号与替换内容配对。该行的 4/19 与存活项可达性可以逐个对照，但运行对象有别。两项手写补丁另用只读属性观测区分：一次检查 `name` 和 `arguments` 的属性描述符，一次检查参数对象的冻结状态。旧版的 170 条拒绝记录用于离线回放，当前 `check.sh` 在原版和修复版分别重跑全部 256 组并生成证书。[原输入域](../evidence/gate/unit4-args/domain.json) · [原版观测](../evidence/gate/unit4-args/baseline.json) · [单元报告](history/gate/unit4-args.md)

## 判据的读取方式

- **组件差分**把同一批受控输入分别交给可执行 Lean 模型和真实 TypeScript 入口，比较返回值。下表注明具体组件；跨单元共用的卡片组只计一次。单元 49 使用定向输入比较备选规则。
- **执行前预测**表示该单元的真实系统用例在调用对应路径之前，已用 Lean 计算出随后要比较的输出字段。其他**系统用例**也可有独立的状态机预期，但入口通常是 `judge(场景, 观测)`。只有同一输入分别送入两个实现的那部分才列为组件差分。
- **仍靠观测**列区分两种边界。一种是已给出磁盘或传输前缀，再预测另一个通道会显示什么。另一种是只有观测才能回答的事实，例如随机分配了哪个 ID、进程是否真的收到信号。把同一份观测送进两次判定不会增加实现侧证据。

## 逐规格差分结果

默认实现基线是 `2e39e70` 加 `upstream/` 工作树已有修复。在这棵工作树上匹配，只说明所列输入在修复组合上通过。干净原版的运行必须另列基线；Lean 对原版策略的反例本身没有运行原版 TypeScript。差分从同一输入分别取得 Lean 预期与真实实现输出；有的驱动会在整条轨迹结束后统一比较。比较的是表中列出的字段和时序。分配出的 ID 可以通过起始回执绑定为符号；后续的关联、数量、顺序和终态由模型预测。采用物理日志、WebSocket 或浏览器屏障时，表中同时给出观察位置。

迁移到共享模型前的审计构建了单元 9–52 的全部 44 个 Lean 工程，并检查了 2,959 个定理常量的传递公理依赖。主模块中有 424 条公开显式定理及 4 条私有定理。常量数还包括 Lean 自动生成的定理。单元 4 的补验另计。

本表按**规格和比较对象**标记证据。**逐步**指同一组受控操作分别驱动 Lean 和真实 TypeScript，比较每步状态、回执、各次访问或有序事件轨迹；整条轨迹可以在结束后统一断言。**阶段**指按同一场景预先计算结果，在选定的系统屏障核对部分字段。**前缀／单点**指分别重放输入前缀或仅比较一次返回。**系统**指依靠真实浏览器、进程、磁盘或网络观察的事实。**仅模型**表示该输入没有匹配的真实 TypeScript 执行。某一规格可以同时有多种证据。表中的组件或系统次数沿用既有运行记录，本次重新检查驱动与定理。

**2026-11-23 Web 复跑。** 逐行末列对照升级前最后一次已验证的规格和 smh `a2fdf59` 下的结果。Web 套件由 Vitest 调用同版 Lean 判定器，使用现有的 `2e39e70 + fixes.series` 构建。macOS 27.2.1，Chrome 157.0.8103.79。41 个 Web 测试入口累计 **176/176 通过，跳过 0**。其中 154 例来自单元套件（含升级首轮 24 例），另有 22 例为 10、11、12、16 共用的真实 Host 逐步对照。续跑本身完成 152 例。计数包含 Host、WebSocket 和 Chrome 三类，单元 40 的 WebSocket 与屏幕各计两例。

单元 47 实跑本机管道和回环 SSH 两种传输，单元 48 实跑桌面交接；单元 37 保留原有固定身份对照，Issue #2 的在途改写单列。续跑的 37 个入口中，34 个的用例名称与之前的逐例日志也完全匹配。18、24 和共享审核使用逐规格清单已扩充的用例数作为对照。共享审核套件的构建脚本已改用本仓库的分类目录。[共享审核入口](../evidence/shared/run-review-traces.sh)

| 单元 | 规格与实测位置 | 既有实现用例 | 按规格核对后的证据 | Web 回归通过数（上次 → 新版） |
| --- | --- | --- | --- | --- |
| 9 [模型](../lean/properties/approval/unit9-web-approval/Unit9/Proofs.lean) · [系统](../evidence/approval/unit9-web-approval/web-approval.e2e.ts) | 两项并发审批、断线重连、卡片选择及各自的文件效果 | Gateway 160 条序列；Chrome 7 例核对实际可见的那一张卡 | 逐步：Gateway 并发、重连、旧卡回执与首答。阶段：从已送达的帧预测显示的卡。系统：实际帧到达次序。 [驱动](../evidence/approval/unit9-web-approval/compare-gateway.mjs) | 7 → 7 |
| 10 [模型](../lean/properties/approval/unit10-auto-review-switch/Unit10/Proofs.lean) · [系统](../evidence/approval/unit10-auto-review-switch/auto-review-switch.e2e.ts) | 初始人工审批期间切换预设，后续独立审核或停止 | 4 条 Chrome，在切换、答复、审核被挂起和结束时比较卡片、预设、文件与逐次落盘的结果 | 逐步：人工待批时切预设、后续审核及停止后的结算。系统：浏览器按钮及实际文件。 [驱动](../evidence/shared/review-traces.e2e.ts) | 4 → 4；另有 Host 逐步 5 → 5 |
| 11 [模型](../lean/properties/approval/unit11-auto-review-reload/Unit11/Proofs.lean) · [系统](../evidence/approval/unit11-auto-review-reload/auto-review-reload.e2e.ts) | 禁用再启用或文件监视触发 HMR，原审核结束或仍挂起 | 4 条 Chrome，分别核对卸载、重新注册、显式重选时的预设、文件与各调用的落盘结果 | 逐步：卸载、旧审核结束、启用与重选。系统：文件监视触发 HMR。仅模型：直接给新槽一个任意旧代际编号。 [驱动](../evidence/shared/review-traces.e2e.ts) | 4 → 4；另有 Host 逐步 4 → 4 |
| 12 [模型](../lean/properties/gate/unit12-tool-removal/Unit12/Proofs.lean) · [系统](../evidence/gate/unit12-tool-removal/tool-removal.e2e.ts) | 移除工具、撤下投影、恢复服务 | 3 条 Chrome，比旧读取方、会话预设、文件、日志终态。服务重新提供后旧读取方能再次读取，原轮次仍已结束 | 逐步：移除工具注册与撤回投影服务分开比较；挂起审核、后续调用和轮终态。系统：实际插件卸载及旧读取器异常。 [驱动](../evidence/shared/review-traces.e2e.ts) | 3 → 3；另有 Host 逐步 4 → 4 |
| 13 [模型](../lean/properties/turns/unit13-prompt-dedup/Unit13/Proofs.lean) · [系统](../evidence/turns/unit13-prompt-dedup/prompt-dedup.e2e.ts) · [组件](../evidence/turns/unit13-prompt-dedup/compare-admission.mjs) | 同 ID 与不同 ID 并发、无效附件、运行中及完成后丢回执重试 | 受理组件 204 条序列。5 条 Chrome 分阶段按请求 ID 核对入队、用户消息和文件执行 | 逐步：同／异 ID、附件校验、领取、重试与入账；回执丢失另在 Chrome 按重试时点比较。系统：HTTP 回执是否被实际截断。 [驱动](../evidence/turns/unit13-prompt-dedup/compare-admission.mjs) | 5 → 5 |
| 14 [模型](../lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean) · [系统](../evidence/turns/unit14-queue-claim/queue-claim.e2e.ts) · [组件](../evidence/turns/unit14-queue-claim/compare-claims.mjs) | 编辑、移除、插话各自早于或晚于领取 | 781 条修改与领取序列，另有 496 条领取序列。6 条 Chrome 核对 RPC、领取、模型输入和文件 | 逐步：编辑、移除、插话、领取的回执与剩余队列。阶段／系统：六种 RPC 交错的模型输入、落盘及文件效果。 [驱动](../evidence/turns/unit14-queue-claim/compare-claims.mjs) | 6 → 6（升级首轮） |
| 15 [模型](../lean/properties/approval/unit15-approval-recovery/Unit15/Proofs.lean) · [系统](../evidence/approval/unit15-approval-recovery/approval-recovery.e2e.ts) | 多窗竞争、刷新、旧答复及回执丢失 | Gateway 32 条序列；4 条 Chrome 分别核对两扇窗口、决定和实际文件 | 逐步：两窗的先答、旧答、重投、刷新／重连后的待办与决定。系统：真实窗口渲染及持久化。 [驱动](../evidence/approval/unit15-approval-recovery/compare-replies.mjs) | 4 → 4 |
| 16 [模型](../lean/properties/approval/unit16-auto-review-failure/Unit16/Proofs.lean) · [系统](../evidence/approval/unit16-auto-review-failure/auto-review-failure.e2e.ts) | 审核超时、提供方失败、输出或协议错误、转人工允许或拒绝 | 6 条 Chrome，在首审、人工待批、下一调用独立待审和最终结算时核对卡片、写入及结果 | 逐步：各类技术失败、转人工允许或拒绝、下次调用独立审核及效果计数。系统：具体诊断文案及人工界面。 [驱动](../evidence/shared/review-traces.e2e.ts) | 6 → 6；另有 Host 逐步 9 → 9 |
| 17 [模型](../lean/properties/turns/unit17-stop-boundary/Unit17/Proofs.lean) · [系统](../evidence/turns/unit17-stop-boundary/stop-boundary.e2e.ts) | 批准后分派前停止，工具启动后停止，随后出现迟到答复或输出 | 生产分派管线 15 条序列，5 条 Web 用例对照停止前后、排空及终态 | 逐步：停止和分派的次序、入口、排空与返回码；Chrome 另比较迟到答复、文本和文件。系统：实际信号送达、进程退出。 [驱动](../evidence/turns/unit17-stop-boundary/compare-pipeline.mjs) | 5 → 5 |
| 18 [模型](../lean/properties/turns/unit18-model-stream-retry/Unit18/Proofs.lean) · [系统](../evidence/turns/unit18-model-stream-retry/model-stream-retry.e2e.ts) | 模型流中断、重试成功、最终失败、用户停止 | 生产重试器 50 条序列，7 条 Web 用例对照每次尝试入账、调用和实际效果 | 逐步：启动、退避、重试或停止；Web/SSE 逐次对照缓冲、历史和效果。仅模型：对已提交的同一批再次调用内部执行入口；重复结束帧另有实测。 [驱动](../evidence/turns/unit18-model-stream-retry/compare-retry.mjs) | 7 → 7 |
| 19 [模型](../lean/properties/recovery/unit19-tool-job-results/Unit19/Proofs.lean) · [系统](../evidence/recovery/unit19-tool-job-results/tool-job-results.e2e.ts) · [组件](../evidence/recovery/unit19-tool-job-results/compare-jobs.mjs) | 原生与 PTC 批次逆序完成，后台任务以原 job ID 连接各通道 | Job 注册表 60 条序列。4 条 Chrome；四个后台生产者每结算一个便按原 ID 核对整组状态和输出，最终对齐界面、模型读游标和磁盘 | 逐步：Job 写入、观察、消费、竞争终态；阶段：Native/PTC 批次逆序完成的提交前缀和最终结果。系统：实际分配的 Job ID 跨通道关联。 [驱动](../evidence/recovery/unit19-tool-job-results/compare-jobs.mjs) | 4 → 4 |
| 20 [模型](../lean/properties/recovery/unit20-result-stream-recovery/Unit20/Proofs.lean) · [系统](../evidence/recovery/unit20-result-stream-recovery/result-stream-recovery.e2e.ts) | 回复或工具结果传输中断线、刷新或切会话 | 持久日志 6 条序列、48 步，助手流帧 108 条序列，8 条 Chrome 对比截断、恢复及终态的可见内容和磁盘，同时核对另一会话 | 逐步：助手帧和持久日志分别比较重开、缺口、重复与外会话输入。阶段：八种 Web 恢复场景的可见前缀及终态。系统：真实断线和落盘边界。 [驱动](../evidence/recovery/unit20-result-stream-recovery/compare-journal.mjs) | 8 → 8 |
| 21 [模型](../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean) · [系统](../evidence/recovery/unit21-host-crash-recovery/host-crash-recovery.e2e.ts) | 入队、领取、工具效果前后崩溃，原请求重试 | 5 个真实崩溃点，分开核对磁盘前缀、只读视图、接管、重试和再次重启的身份与效果 | 前缀：从入队、领取、入账前缀比较原双 ID 的恢复。逐步（组件）：20 组双队列输入，比较恢复目标及按步、按轮领取的双 ID。其中 12 组还比较最终剩余队列。阶段（Host）：五个切点从既定事件前缀推导日志与效果，在退出、接管、重试及唤醒屏障核对。系统：杀进程时落盘的位置及物理副作用。 [驱动](../evidence/shared/compare-cold-repair.mjs) | 5 → 5（升级首轮） |
| 22 [模型](../lean/properties/delivery/unit22-file-delivery/Unit22/Proofs.lean) · [系统](../evidence/delivery/unit22-file-delivery/file-delivery.e2e.ts) | 每轮交付、预览与下载、文件删除、重启恢复公告及摘要失效 | 2 条 Chrome，交付卡按会话和轮次比，字节按来源比；暖态和连续两次冷启动均核对公告、摘要 HTTP 状态和卡片 | 单点：给定归属与路径时的字节或缺失。阶段：禁用交付工具、卡片归属、公告与摘要在暖态和两次冷启的结果。系统：打开和下载菜单行为。 [驱动](../evidence/shared/compare-delivery.mjs) | 2 → 2 |
| 23 [模型](../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean) · [系统](../evidence/approval/unit23-approval-host-crash/approval-host-crash.e2e.ts) | 待批时崩溃、补记取消、已决定项保持、旧窗口失效和新审批 | 4 条 Gateway 流与请求 ID 对照；2 条 Host 和 Chrome 回归，比原 ID 的待办、补写、重新批准、磁盘和再次重启 | 逐步：新旧窗口和事件回执；前缀：按原 ID 补决定及保留已有决定。阶段：两次真实冷恢复。仅模型：独立伪造 Host 代际这一输入。 [驱动](../evidence/approval/unit23-approval-host-crash/compare-windows.mjs) | 2 → 2 |
| 24 [模型](../lean/properties/isolation/unit24-web-identity/Unit24/Proofs.lean) · [系统](../evidence/isolation/unit24-web-identity/web-identity.e2e.ts) · [组件](../evidence/isolation/unit24-web-identity/compare-approval.mjs) | 登录身份、待批项、共享时间线、审批端点及文件入口 | 15 条 Gateway 序列，另有 4 条 owner Peer 与事件归属序列；85 条真实 Connection、媒体 GET/HEAD 和读取策略序列、4 组策略输入；新增 2 条 Chrome，分别跟踪共享时间线期间原审批落盘、原文件下载与媒体 GET/HEAD。四条 Chrome 均已复跑通过，其中两条原拒绝用例加入了执行前预测。读者可读共享时间线，但答复审批被拒，决定与执行次数均为 0；所有者随后批准，落盘 1 条决定，工具执行 1 次。读者的 stat、read、readBytes 均被拒，两个媒体 URL 的 GET 和 HEAD 均返回 403；所有者下载与媒体读取均得到原文件内容 | 逐步：Peer、能力、事件归属、会话读取和媒体请求。单点：策略矩阵。阶段：四条 Chrome，含原来两条跨身份拒绝。系统：真实登录、零执行、文件传输。 [驱动](../evidence/shared/compare-viewer-policy.mjs) | 4 → 4 |
| 25 [模型](../lean/properties/isolation/unit25-revocation/Unit25/Proofs.lean) · [系统](../evidence/isolation/unit25-revocation/revocation.e2e.ts) | 撤销时的新请求、待返回附件、已读下载、运行中任务；路径替换与版本 | 4 条 Chrome。模型和文件写入共享预先选定的内容。在读取、撤销、换文件、发布处核对；24 组生产 HTTP 路由输入另比重定向与最终字节 | 逐步（HTTP 回应轨迹）：版本请求的重定向序列及最终字节；单点：授权轨迹后的 job/follow 决定。阶段：撤销时的新请求、待返回附件、已读下载、已启动任务及观察者。系统：实际传输与任务效果。 [驱动](../evidence/shared/compare-delivery.mjs) | 4 → 4 |
| 26 [模型](../lean/properties/gate/unit26-call-identity/Unit26/Proofs.lean) · [系统](../evidence/gate/unit26-call-identity/call-identity.e2e.ts) · [组件](../evidence/shared/compare-call-visits.mjs) | 正常调用从策略到执行、结果和审计的身份引用 | 生产管线逐访问点对照；真实 Web 用例核对工具体与日志 | 逐步：正常策略、守卫、工具体、结果各访问点的身份引用。阶段／系统：Native/PTC 父子树与磁盘身份；PTC 外壳入口由子调用与外层结果间接核对。 [驱动](../evidence/shared/compare-call-visits.mjs) | 2 → 2 |
| 27 [模型](../lean/properties/agents/unit27-concurrent-lineage/Unit27/Proofs.lean) · [系统](../evidence/agents/unit27-concurrent-lineage/concurrent-lineage.e2e.ts) | 两个 agent 并发与嵌套 PTC 的父、根调用归属 | 4 条 Web，在两个启动和两个结束屏障对照两条树与磁盘，PTC 实测至第 4 层 | 阶段：两 lane 启动和反序结束时的归属；嵌套 PTC 实测到第四层。仅模型：任意有限深度的直接父节点和根不变。 | 3 → 4；8 份错配观测均拒绝 |
| 28 [模型](../lean/properties/agents/unit28-sibling-agents/Unit28/Proofs.lean) · [系统](../evidence/agents/unit28-sibling-agents/sibling-agents.e2e.ts) | 同父兄弟共用 callId 时子会话结果和父通知归属 | 4 条 Web，按释放顺序比两份子日志及父通知 | 逐步：已结算的子轮次生成的父通知前缀。阶段／系统：同父兄弟共用 callId，Web 的两个子日志与父会话真实收件。 [驱动](../evidence/agents/unit28-sibling-agents/compare-notices.mjs) | 4 → 4 |
| 29 [模型](../lean/properties/agents/unit29-sibling-cancel/Unit29/Proofs.lean) · [系统](../evidence/agents/unit29-sibling-cancel/sibling-cancel.e2e.ts) | 取消一个兄弟、迟到结果及父会话通知 | 8 条 Web，按停止、释放、排空顺序比较各会话的结算和通知 | 逐步：选中一个兄弟停止、迟到返回、反序完成后的两份结果。阶段／系统：真实停止信号、子会话落盘与父通知。 [驱动](../evidence/agents/unit29-sibling-cancel/compare-siblings.mjs) | 8 → 8（升级首轮） |
| 30 [模型](../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean) · [系统](../evidence/agents/unit30-child-rewake/child-rewake.e2e.ts) | 取消后重新唤醒，共用旧 ID，区分旧轮和新轮 | 5 条 Chrome，核对通知、日志及两张卡；轮号相对于该子 agent 首次自有轮次比较 | 逐步：共享组装器的跨轮卡片。阶段：五个 Web 屏障的状态都由同一唤醒转移函数推导，分别核对排空、重唤醒、新工具启动和通知。仅模型：旧轮返回进入已运行的新槽；当前 Host 的排空屏障排除这一交错。 [驱动](../evidence/ui/unit35-paged-card/compare-windows.mjs) | 5 → 5（升级首轮） |
| 31 [模型](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean) · [系统](../evidence/agents/unit31-same-turn-calls/same-turn-calls.e2e.ts) · [组件](../evidence/agents/unit31-same-turn-calls/compare-readback.mjs) | 同批重复声明执行前拒绝且日志可读，同轮分步复用分别显示 | 1,600 组读取器输入。7 条 Chrome，拒绝时同时核对声明、失败记录、轮终态和零工具效果 | 单点：整组声明／完成关系是否可读。逐步：共享组装器的两张分步卡。阶段／系统：按提供方声明、流结束、轮结束和刷新推导拒绝路径的期望，核对零执行及真实读回。 [驱动](../evidence/agents/unit31-same-turn-calls/compare-readback.mjs) | 7 → 7 |
| 32 [模型](../lean/properties/recovery/unit32-call-restart/Unit32/Proofs.lean) · [系统](../evidence/recovery/unit32-call-restart/call-restart.e2e.ts) | 重启后可继续提交，分步调用分别恢复 | 2 条 Host 和 Chrome，按暖态、冷读、重新开窗、刷新及续跑比较执行、请求数和卡片 | 逐步：共享 UI 组装器的分步卡。阶段：批次拒绝后的续跑，暖态、冷开、刷新、续跑各自的请求和卡片。系统：真实重启和日志。 [驱动](../evidence/ui/unit35-paged-card/compare-windows.mjs) | 2 → 2 |
| 33 [模型](../lean/properties/recovery/unit33-interrupted-step/Unit33/Proofs.lean) · [系统](../evidence/recovery/unit33-interrupted-step/interrupted-step.e2e.ts) | 第二次执行已启动，结果未落盘 | 1 条真实崩溃，比较磁盘、只读视图、接管补记未知、界面和实际执行次数 | 单点：对给定崩溃切点，修复器返回未知及来源序号（共用 34 的模型）。逐步：共享分页投影。阶段／系统：真实 Host 的只读、接管、零重跑与首次文件效果。 [驱动](../evidence/shared/compare-cold-repair.mjs) | 1 → 1 |
| 34 [模型](../lean/properties/recovery/unit34-unstarted-step/Unit34/Proofs.lean) · [系统](../evidence/recovery/unit34-unstarted-step/unstarted-step.e2e.ts) | 第二次已声明而尚未启动 | 1 条真实崩溃，按恢复阶段比未启动、同一步工具名与参数、原结果和执行次数 | 前缀：给定切点补未启动及空来源；8 组 fork 输入在生产子日志与组装器核对补记和卡头。[fork 驱动](../evidence/recovery/unit34-unstarted-step/compare-fork.mjs) 逐步：共享投影按页补回同一步声明。阶段／系统：实杀后两张卡和工具未执行。 [驱动](../evidence/shared/compare-cold-repair.mjs) | 1 → 1 |
| 35 [模型](../lean/properties/ui/unit35-paged-card/Unit35/Proofs.lean) · [系统](../evidence/ui/unit35-paged-card/paged-card.e2e.ts) · [组件](../evidence/ui/unit35-paged-card/compare-windows.mjs) | 未启动卡片的分页恢复与刷新 | 2 条 Chrome，每次补页比两张卡；仅补第二步声明是受控页 | 逐步：每个历史窗口的未启动卡、声明来源、启动优先与先前卡。系统：Chrome 原生分页、受控只补声明与刷新；二者单列。 [驱动](../evidence/ui/unit35-paged-card/compare-windows.mjs) | 2 → 2 |
| 36 [模型](../lean/properties/ui/unit36-paged-unknown/Unit36/Proofs.lean) · [系统](../evidence/ui/unit36-paged-unknown/paged-unknown.e2e.ts) | 未知结果卡片、启动记录尚未加载、跨页刷新 | 3 条 Chrome，比每个窗口的卡头、结果和最终执行次数；仅补声明是受控页 | 逐步：共享组装器的未知卡、可见启动或仅声明的补页。单点：共享修复器的未知来源。系统：默认分页与受控只补声明，以及实际执行次数。 [驱动](../evidence/ui/unit35-paged-card/compare-windows.mjs) | 3 → 3 |
| 37 [模型](../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean) | 正常身份沿调用链的引用；三项批准后改写 | 正常身份有生产差分。原版 Host 改写后的工具体入口另见 issue #2，本轮排除 | 逐步：正常身份在真实管线各访问点保持及拒绝路径。仅模型：从相同日志投影不能唯一反推完整身份。issue #2 指定的三项入口不计入此次清单。 [驱动](../evidence/shared/compare-call-visits.mjs) | 5 → 5 |
| 38 [模型](../lean/properties/recovery/unit38-job-host-crash/Unit38/Proofs.lean) · [系统](../evidence/recovery/unit38-job-host-crash/job-crash.e2e.ts) | 后台输出消费、尾部写入、终止或停止及崩溃 | 4 条真实 Host 轨迹，受控生产者在写入与结束之间暂停，比较消费、通知和重启后的执行数 | 阶段：在热态和两次冷开比注册、持久输出、通知和 follow。系统：进程死亡、PID 及真实写入。仅模型：旧生产者闭包在冷启动后向新注册表提交。 | 4 → 4 |
| 39 [模型](../lean/properties/recovery/unit39-torn-result/Unit39/Proofs.lean) · [系统](../evidence/recovery/unit39-torn-result/torn-result.e2e.ts) | JSONL 或 Zstd 日志残尾、冷修复、重新审批和再次重启 | 6 条真实 Host 用例比落盘前缀、冷读、修复、后续审批与结果 | 逐步：10 组逐行 JSONL 坏行／EOF 的错误和条数。单点：930 组截断、分块后扫描结束的字节边界。阶段／系统：JSONL/Zstd 崩溃生命周期；Zstd 解码算法无对应 Lean 差分。 [驱动](../evidence/recovery/unit39-torn-result/compare-framing.mjs) | 6 → 6 |
| 40 [模型](../lean/properties/recovery/unit40-job-follow/Unit40/Proofs.lean) · [系统](../evidence/recovery/unit40-job-follow/job-follow.e2e.ts) | 后台输出的断线续读、缺口、状态和 EOF | 2 条真实 WebSocket 与 2 条 Chrome；核对偏移、stdout/stderr、终态帧和屏幕 | 单点：给定缓冲、容量及游标的缺口和读取结果。逐步（WebSocket）：各连接的有序帧投影。阶段：Chrome 缺口状态。系统：传输分包、实际屏幕。 [驱动](../evidence/recovery/unit40-job-follow/compare-ring.mjs) | WebSocket 2 → 2，屏幕 2 → 2 |
| 41 [模型](../lean/properties/ui/unit41-live-pagination/Unit41/Proofs.lean) · [系统](../evidence/ui/unit41-live-pagination/live-pagination.e2e.ts) · [组件](../evidence/ui/unit41-live-pagination/compare-windows.mjs) | 旧页、实时流与重复投递的合并 | 108 条窗口序列及 108 条重复投递序列，每条重复投递有 5 个窗口。2 条 Chrome 对齐实际分页、磁盘和完整可见序列 | 逐步：初始页、旧页、实时消息、重复投递后各窗口，包括同文本不同消息。系统：真正发起的分页 RPC、物理日志与 Host 页边界。 [驱动](../evidence/ui/unit41-live-pagination/compare-windows.mjs) | 2 → 2 |
| 42 [模型](../lean/properties/turns/unit42-manual-retry/Unit42/Proofs.lean) · [系统](../evidence/turns/unit42-manual-retry/manual-retry.e2e.ts) | 失败和停止竞争、退避后手动重试、重复 RPC | 3 条 Host；分别在执行中和成功后重投，比较回执、轮次及模型请求 | 前缀：每个日志前缀上可续跑的终态及受理标志。逐步（Host）：503、超时与停止的先后，手动重试及重复 RPC 的回执、用户入账和轮次。系统：真实时钟和请求。 [驱动](../evidence/turns/unit42-manual-retry/compare-journal.mjs) | 3 → 3 |
| 43 [模型](../lean/properties/turns/unit43-external-stop/Unit43/Proofs.lean) · [系统](../evidence/turns/unit43-external-stop/external-stop.spec.ts) | 子进程启动后停止、实际写入及排空 | 3 条进程用例，在两次写入、停止信号、退出及终态后重投处核对效果和结果 | 逐步（AgentLoop）：按外部写入、停止、退出与终态后的重投逐次核对信号、结果及效果。系统：OS 是否及何时退出；无通用进程调度器差分。 | 本机运行时套件，另计 |
| 44 [模型](../lean/properties/isolation/unit44-ptc-budgets/Unit44/Proofs.lean) · [系统](../evidence/isolation/unit44-ptc-budgets/ptc-budgets.spec.ts) · [组件](../evidence/isolation/unit44-ptc-budgets/compare-ledger.mjs) | PTC 时间和输出预算，旧回调迟到时下一次调用独立完成 | 9 条真实运行时用例，含两种执行模式的迟到回调；输出账本另有 4,959 组单条投影和 680 组多条逐步写入、终态预留 | 逐步：多条输出的写入、截断及终态预留。单点：单条文本预算。阶段：两种 PTC 模式迟到回调。仅模型：向已销毁执行器独立投递打印。 [驱动](../evidence/isolation/unit44-ptc-budgets/compare-ledger.mjs) | 本机运行时套件，另计 |
| 45 [模型](../lean/properties/delivery/unit45-large-delivery/Unit45/Proofs.lean) · [系统](../evidence/delivery/unit45-large-delivery/large-delivery.e2e.ts) | 超限下载与允许下载，保留卡片及失败提示 | 2 条 Chrome，比点击、尚未读取、Host 已答但浏览器未收到、释放后的文件与提示 | 单点：整文件对字节上限的允许／拒绝及返回正文。阶段：点击、扣留回包、释放后卡片和失败状态。系统：浏览器实际保存的文件。 [驱动](../evidence/delivery/unit45-large-delivery/compare-file.mjs) | 2 → 2 |
| 46 [模型](../lean/properties/turns/unit46-stop-crash-redelivery/Unit46/Proofs.lean) · [系统](../evidence/turns/unit46-stop-crash-redelivery/stop-crash-redelivery.e2e.ts) | 排空、断线重投、停止和两次重启 | 2 条真实 Host，用原请求与消息 ID 对齐每个阶段的日志、请求数和文件 | 逐步（Host）：按同一停止、排空、重投、两次重启日程比消息计数与结果码。系统：原 requestId、持久序号及真实文件。 | 2 → 2 |
| 47 [模型](../lean/properties/delivery/unit47-helper-delivery/Unit47/Proofs.lean) · [系统](../evidence/delivery/unit47-helper-delivery/helper-delivery.e2e.ts) | helper 文件来源、连接中断和下载发布 | 4 条 Chrome，分别跑本机管道和回环 SSH，核对读取、扣留回包和实际保存 | 单点：stat 后读取或断开，以最终字节摘要或失败比较真实 helper。阶段／系统：保存、扣留回包、管道／回环 SSH。异机部署未测。 [驱动](../evidence/delivery/unit47-helper-delivery/compare-helper.mjs) | 4 → 4 |
| 48 [模型](../lean/properties/delivery/unit48-desktop-handoff/Unit48/Proofs.lean) · [系统](../evidence/delivery/unit48-desktop-handoff/desktop-handoff.e2e.ts) | 本机桌面打开、真实接收进程和文件归属 | 1 条 macOS 端到端测试，依次打开无效槽、文件 B、文件 A；每次核对 A 的接收回执及实际字节摘要 | 逐步：生产 HTTP 路由每次打开槽位的状态、路径和摘要。阶段／系统：macOS 应用是否收到指定文件。仅模型：把错误回执投递到 Host；Host 无该入站接口。 [驱动](../evidence/shared/compare-delivery.mjs) | 1 → 1 |
| 49 [模型](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean) · [组件](../evidence/gate/unit49-tool-contract/contract.ts) | 列表可见性、审批、守卫、包装器和工具体是否组成同一次调用 | 16 组输入从列出工具开始；可见时再经过生产审批、守卫、包装器、工具体和结果。另有 10 组备选语义对照、4 组父 token/根调用输入和发布类型的只读检查 | 逐步：普通调用列表、审批、守卫、包装器、工具体和结果的访问序列；另有正常调用间的来源引用对照。备选规则与只读类型检查另计。批准后变更见下两行。 [驱动](../evidence/gate/unit49-tool-contract/contract.ts) | 固定结果的 Web 轨迹计入 37 |
| 49 · 父 token | 批准后只改 父 token，固定同一可执行工具视图 | [`fixed_view_parent_only`](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean#L212) | **组件差分。** 更换、增加、移除父引用，在两份目录各跑一次。逐快照比对选中的原定义、父不匹配、根匹配及完整身份不匹配。审批次数与真正的工具体入口仍仅有源码和定理。[驱动](../evidence/gate/unit49-tool-contract/compare-fixed-view.mjs) | 固定工具视图的组件对照，未计入 Web |
| 49 · 根调用 ID | 批准后只改 根调用 ID，固定同一可执行工具视图 | [`fixed_view_root_only`](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean#L219) | **组件差分。** 两份目录各测试一次只改根 ID。逐快照比对选中的原定义、父匹配、根不匹配及完整身份不匹配。审批次数与真正的工具体入口仍仅有源码和定理。[驱动](../evidence/gate/unit49-tool-contract/compare-fixed-view.mjs) | 固定工具视图的组件对照，未计入 Web |
| 50 [模型](../lean/properties/isolation/unit50-ptc-network/Unit50/Proofs.lean) · [系统](../evidence/isolation/unit50-ptc-network/ptc-network.spec.ts) | Worker 经代理访问受控目的端 | 3 条真实 Seatbelt 部署，按跳核对代理与目的端收到的请求顺序、数量及 Worker 结果 | 逐步（仅端点轨迹）：三种部署预先计算有序跳点和 Worker 结果，结束后与受控服务记录比较。系统：实际内核和代理转发。未对 Seatbelt 内部规则做逐步差分。 | 本机运行时套件，另计 |
| 51 [模型](../lean/properties/isolation/unit51-ptc-admission/Unit51/Proofs.lean) · [系统](../evidence/isolation/unit51-ptc-admission/ptc-admission.spec.ts) | 重叠回调准入、数量与字节占用、重复结算、再次准入 | 8 条运行时用例；两种完成顺序逐步读取生产计数器。调用编号来自夹具实际进入的绑定 | 逐步：真实绑定重叠、按两种次序释放、再准入的计数与字节。阶段／系统：Worker 是否启动、堆参数与结果。仅模型：独立释放任意空闲 ID；RSS 未测。 | 本机运行时套件，另计 |
| 52 [模型](../lean/properties/approval/unit52-ptc-child-consent/Unit52/Proofs.lean) · [系统](../evidence/approval/unit52-ptc-child-consent/child-consent.e2e.ts) · [组件](../evidence/approval/unit52-ptc-child-consent/compare-receipts.mjs) | 父子审批顺序、首次结算、拒绝后的重投 | 3 条 Chrome 比每次申请及决定、可见按钮、文件和刷新；7 条 Gateway 序列重投同一客户端收到的真实回执，同时比 RPC 与实际决定 | 逐步：父子审批、旧回执重投、首个决定与待办。阶段：两次选择前后的审批、文件及刷新。仅模型：本次子请求创建前向其投递有效的未来回执。 [驱动](../evidence/approval/unit52-ptc-child-consent/compare-receipts.mjs) | 3 → 3 |

## 七项实现问题的模型与复核基线

编号沿用内部问题汇总。上轮用带修复的工作树复跑了单元 21、23、25、30、31、34 的 24 条系统回归，分别为 5、2、4、5、7、1 条，全部通过。单元 31 的 7 条同时覆盖 #1 和 #4，只计一次。

| 问题 | 模型能推出什么 | 本轮实际运行 |
| --- | --- | --- |
| #1 同批重复 ID（31①） | 对任意完成排列，原写入策略生成的批次可读当且仅当声明 ID 唯一。修复版先用 `admit` 判定；`rejectedBatchSteps` 从每个临时声明、流结束、轮结束和刷新推导观测。 | 1,600 对声明与完成序列送入真实 v4 读取器。单元 31 的 7 条 Chrome 回归包含拒绝路径和分步显示。读取器差分及 Web 阶段核对各自计数。[定理与状态转移](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean) |
| #2 冷恢复吞输入（21） | 原策略清除未入账的领取，重试仍因已见 requestId 返回 accepted；修复按原目标恢复。下一步只取 next-step，下一轮也可取下一条 next-turn。定理覆盖任意长度的已领取记录、未领取队列及领取序列。恢复保留未入账消息在各自队列中的次序。此后无新消息入队时，普通消息按轮边界数取前缀。 | 7 组修复前缀、20 组真实修复器与 inbox 消费器差分、5 条 Host 冷恢复回归。模型给工具写入的位置由场景指定；磁盘上的写入与重启后的零重跑在系统屏障核对。[队列驱动](../evidence/shared/compare-cold-repair.mjs) · [RPC 去重入口](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/api/session-controller/src/commands.ts#L325) |
| #3 未启动卡头（34） | 原策略只查启动，修复从同一步声明取卡头。fork 只继承切点以前的事件：即使父会话后来完成，子会话仍按自己继承的前缀补未启动。fork 专项定理直接比较同一前缀，只要它含声明且没有匹配的启动，原策略给出空卡头，修复策略给出该声明。 | 14 组冷修复切点。8 组生产 `buildForkSeed` 与卡片投影输入覆盖同／不同 ID 和四个切点，核对补记、来源和卡头，并检查父日志原样保留。fork 的实测在组件层；另有真实冷重启用例。[fork 驱动](../evidence/recovery/unit34-unstarted-step/compare-fork.mjs) |
| #4 卡片串号（30、31②） | 按裸 ID 组装会把后一个结果贴到首张卡；按出现位置区分两个结果。单元 30 的通知预测、五个屏障和最终判据共用同一唤醒状态机。 | 单元 30 的 5 条及单元 31 的 7 条 Chrome 均通过。唤醒、真实工具返回和通知按阶段核对；共享卡片组装器另有逐次加页的组件差分。[唤醒模型](../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean) · [卡片定理](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean) |
| #5 工具参数及身份（4） | 将预期调用和实际访问按 callId、根 ID、agent、工具集和父引用绑定。身份判据检查各访问点与已记录调用的关系。另有分派定理：在给定的名字查找与参数校验下，若一个可接受输入的工具定义能被选到，所有实际工具体都与日志期望一致当且仅当它就是期望的定义。 | 普通 Native 和一层 PTC 子调用，干净基线与当前工作树各 16 组。核对策略、工具体、结果以及持久化日志。受信钩子运行中改写字段后的可达性仍单列。变异结果见[单元 4 报告](history/gate/unit4-args.md)。 |
| #6 审批缺补记（23） | 对未决定审批按原 ID 补 cancelled，保留已有决定。原策略没有该补记，重复接管修复版不再追加。 | 25 组生产修复器输入；独立指定 Host 代际仍只在模型中。2 条真实 Host 与 Chrome 用例检查旧窗口和新的审批。[模型与定理](../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean) |
| #7 版本 URL 与字节不符（25） | 单次快照的每个成功响应均满足 URL 版本等于响应体摘要。两次读取夹着替换、且新旧摘要不同时，旧 URL 成功返回新字节构成反例。若在元数据查询前已经稳定替换，两个策略都把旧 URL 重定向到新版本，且后续稳定时返回新内容。 | 24 组修复版真实文件路由输入，覆盖多个版本、空内容和多字节内容；4 条 Chrome 回归含在读取屏障替换文件。没有对竞态在部署中出现的频率作估计。[版本定理](../lean/properties/isolation/unit25-revocation/Unit25/Proofs.lean) · [Web 用例](../evidence/isolation/unit25-revocation/revocation.e2e.ts) |

`hostSteps`、`wakeSteps`、`rejectedBatchSteps` 和 `recoverySteps` 对应的 Web 断言均按阶段计。前三者以受控事件转移生成观测，后者按切点及只读／接管状态投影。真实文件效果、进程退出或整页渲染只在指定屏障采样；这些系统断言不能推广为任意事件交错下的逐步等价性。

## 最终核对：哪些结论仍依赖系统用例或模型输入

本次核对单元 9–52 的模型、传给判定器的参数、生产入口和断言。范围是本仓库的验证套件，排除 issue #2。一次真实运行可以同时提供三种证据：按输入独立推导的结果、从一个已观测通道预测另一个通道的结果、以及脚本直接检查的系统事实。下表按行为归并。

### 仍由系统用例给出证据的部分

文件监视器是否触发、进程是否收到信号等事实要通过系统观察。下表同时标出可以从受控输入事先预测的业务状态。

| 单元 | 具体结论 | 已有差分在哪里截止 |
| --- | --- | --- |
| 9–16 | 生产环境最终送来哪张审批卡、哪个按钮真正可点、实际文件监视器是否触发重载、被撤下的旧对象报什么错、网页显示哪条审核诊断、提交回执是否真的丢失。 | 9 从已捕获的帧顺序预测 DOM；10–12、16 比预设、审核、执行和日志；13–15 比去重、队列及两窗答复。文件监听、网络交付和错误文案靠系统观察。[帧顺序](../evidence/approval/unit9-web-approval/web-approval.e2e.ts) · [错误展示](../evidence/approval/unit16-auto-review-failure/auto-review-failure.e2e.ts) |
| 17–21、23、32–36、38–39、42–43、46 | 停止信号真实送达、进程排空或死亡、文件已经写入、重启后物理日志和浏览器分别看到了什么。19 的 model/Job/Web 同一个实际 ID、20 的线上游标、35–36 的分页 RPC 也在此处核对。 | 调度结果、游标和恢复动作已有输入差分或阶段预测。具体 PID、崩溃时留下的字节、Host 选出的页边界及跨通道收敛由对应系统用例作证。39 的字节扫描组件直接比 JSONL；截损 Zstd 帧经真实 Host 恢复，Lean 接收切点或解压记录，未建模 Zstd 解码。[冷恢复](../evidence/shared/step-crash.ts) · [分页](../evidence/shared/paged-cards.ts) · [残尾](../evidence/recovery/unit39-torn-result/torn-result.e2e.ts) |
| 22 | `present` 未安装时，工具列表、`UNKNOWN_TOOL`、可见失败、零声明、零卡片这一整条链；已删除文件的原生打开状态和下载菜单是否禁用。 | 从插件配置、来源是否存在及文件描述预先预测工具广告、失败码、声明数及卡片。在提供方返回工具调用前核对广告，提交结束后核对失败和投影。暖态、两次冷启动都与 Lean 恢复预测对照。[系统用例](../evidence/delivery/unit22-file-delivery/file-delivery.e2e.ts) |
| 24–25 | 24 的真实读者能看共享时间线，同一身份答复被拒且无执行，所有者随后执行一次；读者七种文件请求均被拒，所有者拿到原字节。25 的取消授权和真实下载、附件、后台进程之间的先后关系。 | **24 的四条 Chrome 用例均通过。** 原审批用例在持有所有者答复、放行前及所有者结算后分别核对决定与效果；文件用例事先预测可读时间线、所有者字节及七条读者请求的判定，同批请求按路由分别比较。另有 Gateway、文件路由、策略和两条正常 Chrome 轨迹分别对照。25 的读取、撤销、发布和终态有阶段预测，鉴权身份及各屏障何时真的到达由系统提供。[24 原用例](../evidence/isolation/unit24-web-identity/web-identity.e2e.ts) · [25 读取屏障](../evidence/isolation/unit25-revocation/revocation.e2e.ts) |
| 26–31 | 进程内的 agent、工具集、token 是否为同一对象；真实 spawn/fork 的子日志、父通知、卡片是否属于同一次运行。26 的 PTC 外壳进入是通过子分派及外层结果间接观察的。 | 正常身份、并发顺序、通知、卡片和日志可读性已有预测；真实引用、进程归属和界面之间的关联来自系统探针。[身份观测](history/gate/unit26-call-identity.md) · [跨轮时序](../evidence/agents/unit30-child-rewake/child-rewake.e2e.ts) |
| 40–41、44–45、47–48、50–52 | 屏幕是否真的显示输出缺口，Chrome 是否保存文件，SSH 是否断开，macOS 应用是否收到文件，Seatbelt 部署下请求实际到哪一跳，Node 实际收到哪些堆参数。 | 帧、页面内容、预算、文件摘要、接收路径、代理跳数、绑定计数、父子审批都有各自的预测。51 的 64/128 MiB 是启动参数断言；没有用内存压力验证 RSS。49 的普通工具契约另外有直接组件差分。[屏幕](../evidence/recovery/unit40-job-follow/job-gap-screen.e2e.ts) · [桌面](../evidence/delivery/unit48-desktop-handoff/desktop-handoff.e2e.ts) · [启动参数](../evidence/isolation/unit51-ptc-admission/ptc-admission.spec.ts) |

### 对上轮 18 个单元的定向补验

计数包括正常对照及既有输入。标注“模型边界”的行保留定理的原始量词，并说明生产接口实际能收到什么。

| 单元 | 输入和验证结果 | 实现证据的边界 |
| --- | --- | --- |
| 9 | 断开后保留原审批卡，对它分别调用允许或拒绝。生产卡片拒绝二次结算，Host 待办未变；重连后原请求仍能处理。160 条序列、944 步匹配。[驱动](../evidence/approval/unit9-web-approval/compare-gateway.mjs) | 旧卡的客户端入口可调用，离线时没有发送新的网络请求。 |
| 11 | 旧审核挂起时禁用插件，等到旧信号中止，在提供方返回前检查卸载仍未完成；返回后重载。新审核挂起时再次结算旧 Promise，只有新提供方能够完成新调用。共享 Web Host 的 22 条序列均通过。[驱动](../evidence/shared/review-traces.e2e.ts) | **模型边界**。旧审核第一次返回前卸载等待活跃审核。独立向新槽传入旧代际编号仍是抽象输入。[卸载路径](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/experimental/auto-review/src/index.ts) |
| 18 | 流中断后重试，给同一次恢复成功的工具批次发两个 SSE 结束标记，比较请求历史、调用、结果、实际文件写入和终态。7 条 Chrome 均通过。[用例](../evidence/turns/unit18-model-stream-retry/model-stream-retry.e2e.ts) | **模型边界**。可重复的是提供方结束帧。Agent 对本步的已提交批次执行后直接返回；没有针对该次提交再调用一次内部 `runBatch` 的 Web 操作。[执行循环](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/src/agent.ts) |
| 19 | 同一 Job 收到先成功后失败、先失败后取消等六种不同终态组合，两边 Job 交换角色。首个终态保持，兄弟任务未变。共 60 条注册表序列通过。[驱动](../evidence/recovery/unit19-tool-job-results/compare-jobs.mjs) | 从生产者的完成 Promise 或注册表 kill 入口操作，逐步读取真实注册表。 |
| 20 | 打开两个有地址的生产 SessionEventStream，投递到另一流、投递重复和迟到序号、向前跳号、释放修复页并继续追加。6 条序列、48 步匹配。页回复前原窗口保持，回复后补齐连续记录。[驱动](../evidence/recovery/unit20-result-stream-recovery/compare-journal.mjs) | 地址位于 follow/page 调用，持久帧本身没有会话字段。这里检查两个真实客户端窗口及其修复请求，传输源由夹具提供。 |
| 22 | 用同一份交付启动三个真实 Host。两次冷恢复后，A、B 的卡片和声明归属保持，A 能下载当前字节，持久公告仍在，原 Host 的变更摘要返回 404，两个冷启动均无模型请求。禁用插件用例也有分阶段预测。2/2 Chrome 通过。[用例](../evidence/delivery/unit22-file-delivery/file-delivery.e2e.ts) | 明确区分交付记录、工作区当前文件和进程内摘要。 |
| 23 | 两项同一所有者的审批，单独改变事件 ID；重连后事件 ID 保持，再用退休流的旧回执回答。4 条序列中首次有效答复只结算对应项。[驱动](../evidence/approval/unit23-approval-host-crash/compare-windows.mjs) | **模型边界**。两条真实 Host 冷恢复回归本轮均通过。线上答复只带 clientId/eventId，不带独立可变的 Host 代际号。[Gateway](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/api/gateway/src/index.ts) |
| 24 | 缺交互能力的 owner、另一个 owner Peer、同一 Peer 的两项不同事件及重复答复，4 条组件序列通过；原 15 条组件序列及 4 条 Chrome 均通过。读者获准读共享时间线，答复后决定和执行次数均为零，七条文件请求都未交付内容。[组件](../evidence/isolation/unit24-web-identity/compare-approval.mjs) · [Chrome](../evidence/isolation/unit24-web-identity/web-identity.e2e.ts) | 被动 Peer 检查能力入口，两个活跃 owner Peer 的比较检查流归属。外部身份提供方签发凭据在本套件之外。 |
| 30 | 5/5 Chrome 复跑。排空期间唤醒和排空后唤醒均观测到旧工具退出早于新工具启动。[用例](../evidence/agents/unit30-child-rewake/child-rewake.e2e.ts) | **模型边界**。更强的定理允许向已经运行的新工具槽投递旧轮返回；该顺序在当前 Host 的排空屏障处被排除。 |
| 35–36 | 输入中分别改变同一步启动记录的工具名、参数或两者，保持声明和调用标识固定。正常结果与结果未知各测四种历史窗口。生产组装器在启动可见时选启动字段，仅有声明的恢复卡取本步声明。共享驱动共 172 组通过，35 的 2 条与 36 的 3 条 Chrome 回归也均通过。[驱动](../evidence/ui/unit35-paged-card/compare-windows.mjs) | 字段矛盾是组件的受控输入。“未启动”在真实崩溃轨迹中没有启动记录。 |
| 38 | 4/4 Host 用例复跑。核对真实生产者 PID、原 Job ID、跨两次重启的日志和执行次数，写入只来自第一个 Host。[用例](../evidence/recovery/unit38-job-host-crash/job-crash.e2e.ts) | **模型边界**。生产者位于被杀进程，冷启动后没有仍能向新注册表写入或结算的旧闭包。 |
| 39 | JSONL 新增 10 组物理输入，区分未终止末行、换行终止的坏行、坏行后继续普通记录或遇到 turn/end，分别运行严格和恢复模式。另有 930 组合法记录截断输入。[扫描驱动](../evidence/recovery/unit39-torn-result/compare-framing.mjs) · [定理](../lean/properties/recovery/unit39-torn-result/Unit39/Proofs.lean) | 严格模式遇到坏行立即报错。恢复模式暂时保留前缀，后续 turn/end 会使扫描失败。抽象 fragment 定理不能直接推广到任意物理损坏或 Zstd 解码。 |
| 44 | 两种执行模式都把独有打印放在旧程序从阻塞调用恢复后的第一条语句，新程序已进入自己的回调。释放后逐项比 Lean 预测，旧输出为空，新输出只有 fresh。9/9 运行时用例通过。[用例](../evidence/isolation/unit44-ptc-budgets/ptc-budgets.spec.ts) | 这是对原程序可见继续执行点的验证。已销毁执行器内部没有可供调用的独立打印入口。 |
| 48 | 1/1 本机桌面用例复跑。先打开 B，独立接收器写出 B 的回执，此时 A 尚未收到；随后 A 的路径和字节均匹配。[用例](../evidence/delivery/unit48-desktop-handoff/desktop-handoff.e2e.ts) | **模型边界**。回执属于外部接收器，Host 没有入站回执接口。 |
| 49 | 4 组输入在两次正常调用中分别保持或改变父 token 和根 ID，均复用同一 callId。对照策略和工具体看到的实际引用，两者之一变化就可区分两次调用。TypeScript 编译检查确认包装器与工具体的发布类型中两个字段均为只读。[驱动](../evidence/gate/unit49-tool-contract/compare-lineage.mjs) · [类型检查](../evidence/gate/unit49-tool-contract/lineage-types.mts) | 这些调用各自经过策略。另已证明，如果两个父或根不同的调用给出相同观测，仅靠这份观测无法判断完整绑定。另有默认 Native 选择器差分，用同一对快照检验两条定理的工具选择和输入身份部分。审批返回、运行中改写和工具体入口未在同一次 Host 调用中实测。 |
| 51 | 在两个真实绑定都在途时，提前结算第三个尚未准入的生产者 Promise；两种完成顺序下，现有数量、字节与归属均保持，随后第三个绑定正常准入与释放。8/8 Node 用例通过。[用例](../evidence/isolation/unit51-ptc-admission/ptc-admission.spec.ts) | **模型边界**。生产入口按绑定自身的完成释放，没有按任意未占用 ID 释放的接口。 |
| 52 | 新父审批之前已有上一组已签发并结算的子回执，分别在新子审批签发前、签发后重投。新父、新子仍各需自己的答复。共 7 条 Gateway 序列通过。[驱动](../evidence/approval/unit52-ptc-child-consent/compare-receipts.mjs) | **模型边界**。可以重投上一组的真实回执；本组未来子审批的 ID 在申请前尚未分配。子审批与文件效果的 3 条 Chrome 完整链也已复跑通过。 |

单元 27 实测四层 PTC，任意深度来自归纳证明。Windows Desktop、异机 SSH、真实掉电及外部身份提供方属于另外的部署范围。这里的通过结论限于当前实现版本、工作树修复和表中的输入。

### 单元 49 的批准身份与分派身份

本节核对 Git 对象 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。`DispatchBinding.Checkpoints` 分开接收批准前的调用和分派时的调用。父 token 按同一次执行中的引用身份比较，根调用 ID 按字符串值比较。下表固定其他字段，假设指定字段**确实已经改变**。匹配指单元 49 的完整身份绑定规格。[模型与定理](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean)

| 已发生的变化 | 原版准备调用时的取值 | 批准与分派是否匹配 | 若到达原生工具入口，且该字段在入口处仍取分派值 |
| --- | --- | --- | --- |
| 只改父 token | 从输入读取可选的父引用，有值时放进执行上下文 | 父不匹配，根匹配，完整绑定失败。包括更换引用、增加父引用和移除父引用 | 工具体收到改变后的父引用状态；该次入口与原批准不匹配 |
| 只改根调用 ID | 取输入的根 ID，缺省时取当前 callId | 父匹配，根不匹配，完整绑定失败 | 工具体收到新根 ID；该次入口与原批准不匹配 |

原版在准备调用时读取这两个值。到达原生工具调用指令时，传给工具体的第二个参数就是该处的执行上下文。Lean 的 `native_entry_after_change` 依据这一参数传递关系，从**入口处**的分派快照推出上表最后一列。若只有更早的快照，还缺从快照到入口之间该字段取值的证据。此前的 `NativeLineage.approved_body_iff` 只用于字段保持原值的对照。[准备调用](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L117-L140) · [工具体入口](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L275-L281)

**审批审计的证据范围。** 原版的 `approval/asked` 写入请求 ID、工具名、可选的 callId 和原因。`approval/decided` 写入同一请求 ID 和决定。单凭这对记录可以关联原请求与决定，不能读出当时的父引用或根 ID。模型中的批准快照需要独立提供。TypeScript 的只读声明也不能充当运行时快照。[审批服务](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/interaction/user-approval/src/index.ts#L252-L261) · [上下文类型](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/contracts.ts#L175-L200)

**批准返回后能否到达工具体。** 新增 `AfterGrant`。入口取 `serviceAsk` 已返回一次允许，终点取原生 `tool.execute` 开始调用的一刻。`parentOnly` 固定其他字段并要求父引用确实改变，`rootOnly` 固定其他字段并要求根 ID 确实改变。两个入口各自用原调用与变更后调用取得这一条路径的分支输入，允许它们有不同的守卫、包装器及解析结果。以下是对批次调度路径、正常信号对象及原生执行上下文的条件推导。[模型与定理](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean) · [批准返回](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L470-L481)

| 已到达的位置 | 决定能否继续的输入 | 可得出的入口结论 |
| --- | --- | --- |
| `prepare` 收到允许 | 当前守卫链对当时上下文的返回或异常，随后原调用方信号是否已取消 | 拒绝、守卫异常或此处已取消，都在调度前结束。[源码](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L204-L232) |
| 批次收到准备结果 | 准备完成时是否已有批调度故障 | 已有故障在调用分派前抛出。准备结果为 `dispatch` 且调度正常时，调度器调用 `pipeline.dispatch`。[源码](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/batch.ts#L154-L179) |
| `tools/execute` 包装器链 | 这次调用是否向下转交到原生回调 | 包装器自行返回或在转交前抛出，原生工具体均未进入。包装器若先转交再抛出，入口判定取决于已转交的调用。[源码](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L306-L314) |
| 原生回调 | 合并后的信号是否仍有效；本次工具解析是否返回可调用的定义 | 此处已取消、解析失败或抛出异常都无法进入。解析返回工具后，下一条工具调用指令即为入口，工具体的返回或异常发生在入口之后。[源码](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L263-L285) |

**两种单字段输入的判定范围。** 只给原批准和已改变的父 token，`parentOnly` 从批准返回开始，首个待定输入是守卫链对该次调用的返回值。只给原批准和已改变的根 ID，`rootOnly` 也停在这一处。如果已知改写发生在包装器中并且该包装器已被调用，前面的守卫与调度就已经通过，首个待定输入随之变成包装器是否转交。具体回调实现与配置也可以用来确定这些输入。两份字段快照本身不确定各回调的行为或异步取消时机。`execute_iff` 给出抽象分支输入与入口可达性的充要条件；模型没有展开回调内部是否另行请求批准，不能由“可达”推出“沿用原批准直接执行”。若固定包装器转交且不取消，默认 Native 后续行为见下表。

**固定包装器转交后的默认 Native 解析。** 本项从一次批准后的包装器正常转交到原生回调开始，包装器不请求审批，信号也未取消。原版 `NativeToolExecutor` 构造管线时使用默认执行源。此时 `resolveExecution` 调用 `ToolsService.executable`；默认执行源没有额外的拒绝回调。工具解析本身不调用审批服务。[Native 构造函数](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tool-executor-native/src/index.ts#L8-L13) · [默认执行源及解析](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L66-L82)

| 包装器批准后仅改动的字段 | Native 自己再次审批 | 是否到达工具体 |
| --- | --- | --- |
| 父 token | 不再请求 | 取决于分派时的工具选择。取得定义则调用该定义；未取得或查找抛错则在入口前结束。 |
| 根调用 ID | 不再请求 | 同一判据。仅凭原批准和新的根 ID，无法确定当时的工具选择。 |

**工具视图未固定时需要的输入。** 有本步骤的工具集时，取调用方作用域下该名称对应的定义。没有步骤工具集时，需要该名称的注册是否带条件，以及在该作用域中是否可见；条件注册在此路径上不参与执行。拿到相应视图就能静态代入，原批准本身不能证明名称在分派时仍可用。解析正常返回空值时，原生分派产生工具未找到的错误；查找抛出的异常另走错误处理。这两种情况都不会进入工具体。结论限于默认 Native 执行器及本次调用到入口为止的 Host 行为。[工具选择规则](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/index.ts#L243-L255) · [入口与异常处理](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/core/tools/src/pipeline.ts#L275-L289)

`NativeResolution.resolver_does_not_request_approval` 覆盖所有模型内的工具选择输入。`enters_selected_definition_iff` 证明进入的定义恰是解析所得的定义，`refines_forwarded_path` 将这个结果接回已有的分派控制流。上述字段与原版工具选择规则之间的对应来自静态源码核对；Lean 检查手写模型，本轮没有运行插件或原 Host。[Lean 解析模型与定理](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean)

**固定同一份可执行工具视图。** 沿用上面的默认 Native、包装器正常转交和信号未取消三个条件。批准时和分派时共用同一份工具视图，原调用在该视图中解析到定义 `d`。两条定理都只假设原调用可解析；变更后的解析结果由模型推导。这里的 `d` 标识具体定义，所以同名工具被另一个定义替换不属于这项规格。[模型与两条定理](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean)

| 唯一变化 | Lean 定理 | Host 从解析到入口 | 单元 49 在工具体入口的身份判定 |
| --- | --- | --- | --- |
| 父 token 变为不同的可选引用 | `fixed_view_parent_only` | 无新审批，进入原定义 `d` | 与分派身份匹配，与原批准身份不匹配 |
| 根调用 ID 变为不同的值 | `fixed_view_root_only` | 无新审批，进入原定义 `d` | 与分派身份匹配，与原批准身份不匹配 |

两条证明都使用 `DispatchBinding.atNativeEntry` 得出 `bodyMatchesDispatch = some true` 和 `bodyMatchesApproval = some false`。这些是关于工具体入口的定理。实际组件比较到工具选择为止。

**固定视图组件差分。** `--fixed-view` 把同一份目录和一对独立快照分别交给 Lean 与生产 TypeScript。每组由真实 `ToolsService.resolve` 创建一个步骤工具集，两个快照共用该对象；默认 `ToolExecutionPipeline.executionMode` 经过 Native 的解析器和 `ToolsService.executable`。夹具记录被选定义的分类回调接收者，按对象引用标记定义。两个检查点各自比较定义标记、父引用相等性、根 ID 相等性及完整输入身份。TypeScript 的完整身份比较由测试独立计算，不能据此认定 Host 自身实施了身份绑定检查。[组件驱动](../evidence/gate/unit49-tool-contract/compare-fixed-view.mjs) · [Lean 判据](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean)

| 差分输入 | 组数 | 第二个快照的比较结果 |
| --- | ---: | --- |
| 仅父 token 改变（换引用、从无到有、从有到无） | 6 | 仍选原定义；父不匹配，根匹配，完整身份不匹配 |
| 仅根调用 ID 改变 | 2 | 仍选原定义；父匹配，根不匹配，完整身份不匹配 |
| 对照（完全相同、只改 callId、改为另一个已知工具、改为缺失工具） | 8 | 分别检查完整匹配、来源相同但完整身份不同、选中另一具体定义、未选中定义 |

在 `2e39e70` 的原版工具组件源码和当前工作区各运行一次，每次均为 **16 组、32 个快照匹配**；两次使用相同输入。两份目录交换工具的排列及定义标记。夹具提供注册内容、作用域和父引用，未挂载插件。单独复跑此项可用 `TSX_TSCONFIG_PATH=upstream/tsconfig.json node --import ./upstream/node_modules/tsx/dist/loader.mjs evidence/gate/unit49-tool-contract/compare-fixed-view.mjs`（先构建单元 49 的 Lean 工程）。

**组件没有经过的步骤。** 对照的第一个快照代表获批输入，未经历真实审批；第二个快照独立构造，未在运行中的包装器里改写。分类入口只做工具选择，未调用 `tool.execute`。因此实际是否再次审批、是否进入原工具体、入口身份及持久化审计均未由本次组件运行观察。前两项在上述默认 Native 前提下已有源码推导与 Lean 定理。

对六个分支分别取继续、停止或未指定，共检查 729 组纯 Lean 输入，逐组核对是否返回第一个停止位置、第一个缺失输入或工具入口。这是控制流模型检查。以下 20 组另测快照与身份的判定。

本次 `--checkpoints` 通过 20 组纯 Lean 输入。更换、增加、移除父引用，只改根 ID，以及原值对照，各覆盖四种证据：入口未知、已知入口前停止、入口观察到分派快照、入口观察到批准快照。原有四组 TypeScript 对照使用分别获准的正常调用；上述 20 组均未计入 TypeScript 差分或 Host 实测。[判据入口](../lean/properties/gate/unit49-tool-contract/Replay.lean) · [原有组件对照](../evidence/gate/unit49-tool-contract/compare-lineage.mjs)

### 查阅每项的模型与运行入口

下列索引保留初审时的模型、定理和入口说明；上表记录补测后的范围。初审系统基线含 169 条 Vitest 用例，当时重跑 164 条。后面的 445 组是初审补充组件的输入数，各表有不同口径。

## 单元 9–20

| 单元及规格 | 可从哪些输入推导什么 | 仍靠观测或有条件的部分 | 真实 TypeScript 对照 |
| --- | --- | --- | --- |
| [9](../spec/approval/unit9-web-approval.md) | 按审批 ID 处理显示、应答、断线、重连和分派；拒绝在任意后续事件中保持终态。 [`rejected_request_stays_closed`](../lean/properties/approval/unit9-web-approval/Unit9/Proofs.lean#L77) | 模型按审批 ID 给出全部可答项；同时待批时 DOM 选择展示哪一项、Socket 真正断开及最终工具效果由 Chrome 用例核对。 | [Gateway 与审批卡](../evidence/approval/unit9-web-approval/compare-gateway.mjs)逐步比对连接、可答项、待办数及两个请求各自的答复；重连核对原 eventId。另有 [7 条 Chrome 用例](../evidence/approval/unit9-web-approval/run.sh)。 |
| [10](../spec/approval/unit10-auto-review-switch.md) | 切换预设保留原待批调用；新调用单独审核；取消的槽位不会被后续审核重开。 [`cancelled_slot_absorbs_future_turn_events`](../lean/properties/approval/unit10-auto-review-switch/Unit10/Proofs.lean#L45) | 专项在 Web Host 内使用可暂停的审核提供方和人工答复接口；真实按钮、文件效果及原审批卡 ID 由 Chrome 用例核对。 | [Web Host 调用链](../evidence/shared/review-traces.e2e.ts)逐步比对预设、三次调用各自的状态和工具体执行次数，含拒绝转人工、停止后释放审核。另有 [4 条 Chrome 用例](../evidence/approval/unit10-auto-review-switch/run.sh)。 |
| [11](../spec/approval/unit11-auto-review-reload.md) | 卸载迁移预设，重载更新审核代际；任意多次重载后旧答复不能批准新请求。 [`old_reply_after_any_reload`](../lean/properties/approval/unit11-auto-review-reload/Unit11/Proofs.lean#L56) | 专项通过实际 Loader 条目卸载及启用 Auto，重载代际以新的 fiber 身份计。文件监视触发 HMR、实际浏览器显示由原系统用例覆盖。 | [Auto 生命周期](../evidence/shared/review-traces.e2e.ts)逐步比对可用性、实例代际、会话预设、各调用结算及效果；含挂起时卸载、双重重载及显式重选。另有 [4 条 Chrome 用例](../evidence/approval/unit11-auto-review-reload/run.sh)。 |
| [12](../spec/gate/unit12-tool-removal.md) | 移除注册只影响可用工具；撤去共享投影会关闭轮次，此后迟到的允许无效。 [`disposed_turn_stays_closed`](../lean/properties/gate/unit12-tool-removal/Unit12/Proofs.lean#L37) | 专项撤回一个受控工具的真实注册。卸载实际 Bash 和搜索插件、旧 getter 的异常及磁盘终态由原系统用例核对。 | [工具注册与投影服务](../evidence/shared/review-traces.e2e.ts)比较注册、投影可用性、轮次释放、预设、按调用的错误码及效果。另有 [3 条 Chrome 用例](../evidence/gate/unit12-tool-removal/run.sh)。 |
| [13](../spec/turns/unit13-prompt-dedup.md) | 按会话和 requestId 受理整组输入；无效附件拒绝整组，重复提交、领取后重试均不重复执行。 [`repeated_delivery_never_inserts_or_executes_twice`](../lean/properties/turns/unit13-prompt-dedup/Unit13/Proofs.lean#L48) | 组件在内存事件日志上重建受理缓存，附件准备可暂停；真实网络回执丢失、文件写入和持久化需在 Web 链路取证。 | [受理控制器与 inbox](../evidence/turns/unit13-prompt-dedup/compare-admission.mjs)逐步比对回执、准备中的 RPC、队列顺序、插入数和领取数。[5 条 Chrome 用例](../evidence/turns/unit13-prompt-dedup/run.sh)中，两条还按输入逐步比对丢回执、重试、工具放行后的真实执行次数。 |
| [14](../spec/turns/unit14-queue-claim.md) | 编辑原位生效、移除后不能领、插话移到步骤队列；领取后旧操作失效。步骤领插话，轮次另领普通队首；任意普通待办保持 FIFO。 [`any_interleaving_claims_at_most_once`](../lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean#L87)、[`draining_preserves_fifo`](../lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean#L101) | 队列边界的批次与剩余队列可直接预测。编辑和插话与 RPC 交错的错误响应、落盘和实际文件效果仅有场景回归。 | 组件差分 · [领取组件](../evidence/turns/unit14-queue-claim/compare-claims.mjs)；系统用例。三种修改各跑修改先到与领取先到。 [用例入口](../evidence/turns/unit14-queue-claim/run.sh) |
| [15](../spec/approval/unit15-approval-recovery.md) | 重连只恢复待批项；连接代际和请求标识共同决定应答归属，首次有效答复后再答无效。 [`arbitrary_replies_settle_at_most_once`](../lean/properties/approval/unit15-approval-recovery/Unit15/Proofs.lean#L57) | 专项使用同一身份的两条 Gateway 事件流，真实 eventId 和 clientId 均由 Gateway 分配。浏览器刷新、按钮和落盘审批由 Chrome 覆盖。 | [双窗口答复](../evidence/approval/unit15-approval-recovery/compare-replies.mjs)逐步比较两窗的待办、回执和两项各自收到的决定。[4 条 Chrome 用例](../evidence/approval/unit15-approval-recovery/run.sh)覆盖刷新、抢答和丢回执。 |
| [16](../spec/approval/unit16-auto-review-failure.md) | 技术故障关闭本次调用；有效拒绝按策略转人工，后续合法调用独立审核。 [`failed_call_leaves_later_review_and_dispatch_available`](../lean/properties/approval/unit16-auto-review-failure/Unit16/Proofs.lean#L67) | 专项由受控提供方发出错误、超时或审核文本；Web Host 按当前会话策略独立决定是否转人工。人工按钮与真实文件效果由 Chrome 核对。 | [真实审核插件](../evidence/shared/review-traces.e2e.ts)比较 ask/never、逐调用审核、人工审批归属、结果顺序、错误码及工具体次数。另有 [6 条 Chrome 用例](../evidence/approval/unit16-auto-review-failure/run.sh)。 |
| [17](../spec/turns/unit17-stop-boundary.md) | 批准至分派之间可停止；已启动工具先排空；停止后迟到输出不延长已交付前缀，轮次只结算一次。 [`stopped_trace_preserves_delivered_prefix`](../lean/properties/turns/unit17-stop-boundary/Unit17/Proofs.lean#L62) | 组件可暂停预执行守卫、分派包装及工具返回。Bash 进程退出、真实文件保留和刷新后的文本由 Chrome 实测。 | [执行管线](../evidence/turns/unit17-stop-boundary/compare-pipeline.mjs)逐步比较包装器进入、工具效果及返回码。[5 条 Chrome 序列](../evidence/turns/unit17-stop-boundary/stop-boundary.e2e.ts)比较审批、停止信号、流文本、磁盘写入与轮次终态。 |
| [18](../spec/turns/unit18-model-stream-retry.md) | 未结算的尝试缓存调用；失败、截断或停止均不能派发该缓存，重试保留用户输入和已执行历史。 [`a_committed_batch_runs_at_most_once`](../lean/properties/turns/unit18-model-stream-retry/Unit18/Proofs.lean#L40) | 调度器专项控制时钟，使用同一提供方、normal 策略。Chrome 使用真实退避计时器、Messages 适配器与本机 SSE 提供方，实测断流和用户停止。 | [重试调度](../evidence/turns/unit18-model-stream-retry/compare-retry.mjs)逐步比较预算、排期、重试实际启动和取消。[7 条 Chrome 序列](../evidence/turns/unit18-model-stream-retry/model-stream-retry.e2e.ts)逐步比较临时调用块、请求历史、日志及实际文件效果。 |
| [19](../spec/recovery/unit19-tool-job-results.md) | 按槽写入乱序结果，按提交前缀发布；Job 状态与输出游标按 ID 更新，观察者不推进模型游标。 [`all_completed_results_follow_submission_order`](../lean/properties/recovery/unit19-tool-job-results/Unit19/Proofs.lean#L49)、[`consuming_one_job_preserves_other_jobs`](../lean/properties/recovery/unit19-tool-job-results/Unit19/Proofs.lean#L80) | 给定批次及完成事件可推导提交前缀，给定 Job 事件可推导读游标；实际 Job ID 来自启动回执，多个通道是否引用相同 ID 仍须核对。 | [本地 Job 注册表](../evidence/recovery/unit19-tool-job-results/compare-jobs.mjs)比较两个正在运行的任务在写入、观察、消费、结束后的输出与游标。[Native 与 PTC 批次](../evidence/recovery/unit19-tool-job-results/tool-job-results.e2e.ts)另比较逆序完成时的提交屏障和最终值。 [复跑](../evidence/recovery/unit19-tool-job-results/run.sh) |
| [20](../spec/recovery/unit20-result-stream-recovery.md) | 按会话、游标和活动尝试重建视图；成功替换临时行，失败撤回，取消保留已交付前缀。 [`contiguous_tail_converges_without_loss_or_duplication`](../lean/properties/recovery/unit20-result-stream-recovery/Unit20/Proofs.lean#L57)、[`projected_reply_at_settlement`](../lean/properties/recovery/unit20-result-stream-recovery/Unit20/Proofs.lean#L92) | 可推导最终消息内容、工具归属和临时行是否撤回；磁盘与传输的完整序号、快照恢复时点由实际通道作交叉核对。 | [浏览器流处理器](../evidence/recovery/unit20-result-stream-recovery/compare-frames.mjs)比较替换基线、外来帧、乱序帧、结算和步骤关闭。[八种 Web 恢复场景](../evidence/recovery/unit20-result-stream-recovery/result-stream-recovery.e2e.ts)在运行前预测最终浏览器标记、工具和轮次结束原因。 [复跑](../evidence/recovery/unit20-result-stream-recovery/run.sh) |

## 单元 21–31

| 单元及规格 | 可从哪些输入推导什么 | 仍靠观测或有条件的部分 | 真实 TypeScript 对照 |
| --- | --- | --- | --- |
| [21](../spec/recovery/unit21-host-crash-recovery.md) | 分别折叠受理索引、待办、领取和用户入账；原版可同时出现“已受理”和待办丢失。修复按原双 ID 重排一次；工具按声明、启动、结果恢复。 [`claimed_prompt_after_crash`](../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean#L60)、[`repeating_recovery_is_idempotent`](../lean/properties/recovery/unit21-host-crash-recovery/Unit21/Proofs.lean#L30) | 给定已持久状态可推导回队、关闭与结果分类；崩溃时究竟落盘到哪条记录、进程/文件效果和实际 requestId 等从 Host 取得。 | [生产日志修复器](../evidence/shared/compare-cold-repair.mjs)比较领取后补入的原请求和消息 ID；实杀 Host 核对物理效果和回执。 [复跑](../evidence/recovery/unit21-host-crash-recovery/run.sh) |
| [22](../spec/delivery/unit22-file-delivery.md) | 交付声明归属会话、轮次及调用；访问按当前来源取字节。重启保留声明和变更公告，内存中的变更明细失效。 [`distinct_owners_never_share_cards`](../lean/properties/delivery/unit22-file-delivery/Unit22/Proofs.lean#L22)、[`cold_restart_drops_live_change_summaries`](../lean/properties/delivery/unit22-file-delivery/Unit22/Proofs.lean#L42) | 从声明和来源文件推导卡片与当前内容；系统返回的具体错误码、错误提示以及变更卡是否可操作由 Web 用例核对。 | [生产文件服务和 HTTP 路由](../evidence/shared/compare-delivery.mjs)比较两个真实目录的同名路径、不同内容和缺失文件。[两次 Host 的交付卡](../evidence/delivery/unit22-file-delivery/file-delivery.e2e.ts)从原始交付脚本预测卡片所属会话和轮次。 [复跑](../evidence/delivery/unit22-file-delivery/run.sh) |
| [23](../spec/approval/unit23-approval-host-crash.md) | 从持久日志收集待批 ID；恢复只补缺失决定，既有决定保留，重复 ID 和重复重启不再追加。旧流的授权失效。 [`restart_resolves_each_pending_ask`](../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean#L111)、[`recovery_is_idempotent`](../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean#L18) | 给定已落盘的申请和决定可推导补记集合；请求、连接代际在真实系统里的标识和迟到回执由 Host 与 Chrome 取证。 | [生产日志修复器](../evidence/shared/compare-cold-repair.mjs)按两项审批的申请和决定顺序比较补出的 ID、结果及部分修复后的重启。 [复跑](../evidence/approval/unit23-approval-host-crash/run.sh) |
| [24](../spec/isolation/unit24-web-identity.md) | 按认证主体、Peer、事件及交互权限决定能否答复；共享时间线权限与文件访问分别判定。 [`owner_reply_is_bound_to_the_issuing_peer`](../lean/properties/isolation/unit24-web-identity/Unit24/Proofs.lean#L18)、[`viewer_file_response_is_independent_of_file_content`](../lean/properties/isolation/unit24-web-identity/Unit24/Proofs.lean#L38) | 从已认证主体、事件流和文件路由推导授权；真实 Cookie 对应哪个 Peer、下载路由与界面的授权配置属于当前部署实测。 | [Host 授权策略](../evidence/shared/compare-viewer-policy.mjs)直接比较 owner/viewer 在共享前后的会话读取、答复入口和三种文件方法的策略决定。Cookie、真实文件传输和媒体路由由 Web 用例覆盖。 [复跑](../evidence/isolation/unit24-web-identity/run.sh) |
| [25](history/isolation/unit25-revocation.md) | 区分撤销前已交付、等待发布和后续新读；后台任务继续，查看权单独撤销。分别建模元数据与正文分读、同一快照取摘要及正文。 [`snapshot_binds_but_split_read_can_violate`](../lean/properties/isolation/unit25-revocation/Unit25/Proofs.lean#L36)、[`two_snapshot_reads_at_same_url`](../lean/properties/isolation/unit25-revocation/Unit25/Proofs.lean#L62) | 文件替换后跳转版本和正文现在从测试源字节独立预测；单元本地差分由输入端计算哈希；共享文件回放另从原始字节独立计算 SHA-256。撤销时点、实际 Job ID、已发或在途响应依赖受控观测。 | [生产文件服务和 HTTP 路由](../evidence/shared/compare-delivery.mjs)比较替换后的跳转、版本与逐次读取的正文。[Host 授权策略](../evidence/shared/compare-viewer-policy.mjs)比较授权变更后的双方 job/follow 决定。Web 用例覆盖在途附件、已开始下载和已运行任务。 [复跑](../evidence/isolation/unit25-revocation/run.sh) |
| [26](history/gate/unit26-call-identity.md) | Native 和 PTC 身份按会话、调用、父与根核对；允许轨迹关联工具体和审计，拒绝没有工具体。 [`accepted_row_binds_execution_and_audit`](../lean/properties/gate/unit26-call-identity/Unit26/Proofs.lean#L35) | 按 Native/PTC 脚本预生成各阶段和父子调用树；引用按首次出现归一化，仅检验相等关系。全程使用同一错误对象的情况不能靠这种编号识别。 | [工具执行管线](../evidence/shared/compare-call-visits.mjs)对两个调用 ID、两个会话及允许/拒绝比较逐阶段的引用绑定。Web 入口另比较 Native/PTC 调用树与日志。 [复跑](../evidence/gate/unit26-call-identity/run.sh) |
| [27](history/agents/unit27-concurrent-lineage.md) | 并发会话中同名 ID 按所属会话隔离；沿调用链推导直接父节点和不变根节点。 [`chain_links_every_level`](../lean/properties/agents/unit27-concurrent-lineage/Unit27/Proofs.lean#L32)、[`accepted_run_separates_shared_id_results`](../lean/properties/agents/unit27-concurrent-lineage/Unit27/Proofs.lean#L54) | 从根节点和子程序组合推导层级；两条 lane 的 session、agent 和工具集引用来自实际运行。真实可达深度已观测到第四层。 | [并发 Host 与 PTC 调用树](../evidence/agents/unit27-concurrent-lineage/concurrent-lineage.e2e.ts)按模式预生成全树，两边各自进入工具体时比对根和子调用，先结束的会话单独取证，随后核对两份日志的启动和反序结算。 [复跑](../evidence/agents/unit27-concurrent-lineage/run.sh) |
| [28](history/agents/unit28-sibling-agents.md) | 兄弟会话各自投影事件，父邮箱按完成顺序接收带发送者的通知。 [`mailbox_replay`](../lean/properties/agents/unit28-sibling-agents/Unit28/Proofs.lean#L26)、[`replay_routes_to_child`](../lean/properties/agents/unit28-sibling-agents/Unit28/Proofs.lean#L32) | 从结束顺序和结果推导父通知与子会话投影；子会话标识取自派生结果，子、父与审计记录的实际归属仍靠关联。 | [子 agent 结算通知](../evidence/agents/unit28-sibling-agents/compare-notices.mjs)从给定的已结算轮次生成真实父通知。[真实兄弟会话](../evidence/agents/unit28-sibling-agents/sibling-agents.e2e.ts)在首次返回和最终结算时比较生产方、磁盘和父模型接到的通知。 [复跑](../evidence/agents/unit28-sibling-agents/run.sh) |
| [29](history/agents/unit29-sibling-cancel.md) | 取消作用于选中的子调用，迟到返回不能替换终态或混入兄弟、父通知。 [`both_schedules_report_only_sibling_value`](../lean/properties/agents/unit29-sibling-cancel/Unit29/Proofs.lean#L36) | 从指定停止对象和完成顺序推导两条终态；模型以实际分配的两把调用键为参数，信号送达哪个工具体由探针确认。 | [并发取消与排空](../evidence/agents/unit29-sibling-cancel/compare-siblings.mjs)比较同 ID 的两个工具体在每次取消或完成后的结果序列。[父会话通知](../evidence/agents/unit29-sibling-cancel/sibling-cancel.e2e.ts)检查第一次到达、最终持久化及模型通知。 [复跑](../evidence/agents/unit29-sibling-cancel/run.sh) |
| [30](history/agents/unit30-child-rewake.md) | 唤醒生成新轮，旧返回沿用旧槽；即使两个 callId 相等，两张卡仍各属自己的轮次。 [`stale_return_preserves_new_slot`](../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean#L18)、[`reused_call_renders_cancel_then_success`](../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean#L34) | 给定调用键、唤醒和旧返回可推导卡片和通知；真实新轮号取自 Host，原单元的界面判定使用已核对的两条审计结果。 | [停止后唤醒](../evidence/agents/unit30-child-rewake/child-rewake.e2e.ts)在新工具体已启动且尚未返回时比较父通知前缀，再比较最终通知。[共享卡片组装器](../evidence/ui/unit35-paged-card/compare-windows.mjs)覆盖两轮卡片。 [复跑](../evidence/agents/unit30-child-rewake/run.sh) |
| [31](history/agents/unit31-same-turn-calls.md) | 批次写入与读取分别建模。任意完成排列下原日志可回读当且仅当批内 ID 唯一；拒绝重复批次保留可读历史。按发生位置分卡可分辨同轮分步复用。 [`original_batch_readable_iff_unique`](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean#L86)、[`occurrence_keys_separate_both_rows`](../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean#L169) | v4 的差分只检查关系读取器是否接受，分页组覆盖分步复用的卡片投影；真实工具是否在执行前拒绝仍由批次场景测量。 | 组件差分 · [v4 回读](../evidence/agents/unit31-same-turn-calls/compare-readback.mjs)；共用[分页组装器](../evidence/ui/unit35-paged-card/compare-windows.mjs)（仅卡片）；系统用例。Chrome 实时与刷新；另与生产 v4 关系校验器逐组比较。 [用例入口](../evidence/agents/unit31-same-turn-calls/run.sh) |

## 单元 32–41

| 单元及规格 | 可从哪些输入推导什么 | 仍靠观测或有条件的部分 | 真实 TypeScript 对照 |
| --- | --- | --- | --- |
| [32](history/recovery/unit32-call-restart.md) | 从已关闭日志恢复会话后可追加合法的新轮；分步复用的两次调用恢复各自的卡片。 [`rejected_history_accepts_valid_followup`](../lean/properties/recovery/unit32-call-restart/Unit32/Proofs.lean#L22)、[`recovered_steps_keep_two_cards`](../lean/properties/recovery/unit32-call-restart/Unit32/Proofs.lean#L42) | 给定已关闭轮次可推导冷读卡片与可追加性。旧、新 Host 物理前缀相同及完整日志与最终卡片的对应由实测比较。 | [Host 冷开与继续运行](../evidence/recovery/unit32-call-restart/call-restart.e2e.ts)从拒绝批次或分步脚本，通过 Lean 的 recover 提前推导暖态、冷态、刷新及继续执行后的卡片。另有共享卡片差分。 [复跑](../evidence/recovery/unit32-call-restart/run.sh) |
| [33](history/recovery/unit33-interrupted-step.md) | 从启动和已结算结果确定未知项；补出的结果必须有尚无结果的启动记录，修复操作不分派工具。 [`every_planned_unknown_has_unsettled_source`](../lean/properties/recovery/unit33-interrupted-step/Unit33/Proofs.lean#L38) | 已由提供方脚本与崩溃屏障预生成两张卡；具体来源序号、PID 及哪一次写入已发生仍取自真实磁盘。 | [生产日志修复器](../evidence/shared/compare-cold-repair.mjs)比较已启动的第二步生成的结果码、序号与来源。另有共享卡片差分及 Host 冷恢复。 [复跑](../evidence/recovery/unit33-interrupted-step/run.sh) |
| [34](history/recovery/unit34-unstarted-step.md) | 区分已声明与已启动；第二步未启动时，从同一步声明恢复卡头，第一步的结果保持原归属。 [`missing_start_separates_head_policies`](../lean/properties/recovery/unit34-unstarted-step/Unit34/Proofs.lean#L46)、[`repaired_head_matches_projection`](../lean/properties/recovery/unit34-unstarted-step/Unit34/Proofs.lean#L53) | 卡头、参数与恢复分类可在 Host 启动前算出；物理日志无第二次启动、进程确实重启及无自动写入须单独验证。 | [生产日志修复器](../evidence/shared/compare-cold-repair.mjs)比较仅声明的第二步生成的结果码和空来源；已完成的第一步保持原结果。[fork 前缀与卡头](../evidence/recovery/unit34-unstarted-step/compare-fork.mjs)另比较父日志已完成、子日志只继承前缀的 8 个输入。另有共享卡片差分及 Chrome。 [复跑](../evidence/recovery/unit34-unstarted-step/run.sh) |
| [35](history/ui/unit35-paged-card.md) | 将历史页前置到当前窗口，按步骤及序号选卡头；已有启动优先，否则取本步声明。缓存须重新发布后界面才能看到卡头。 [`loading_pages_equals_loading_them_together`](../lean/properties/ui/unit35-paged-card/Unit35/Proofs.lean#L52)、[`declaration_needs_republication`](../lean/properties/ui/unit35-paged-card/Unit35/Proofs.lean#L62) | 初页及每次前置页的卡头由输入事件推导。受控分页与刷新对应哪些真实 RPC 时序仍需 Chrome 取证。 | 组件差分 · [分页组装器](../evidence/ui/unit35-paged-card/compare-windows.mjs)；执行前预测；系统用例。未启动结果页先到；一次补齐或先单独补入第二步声明。 [用例入口](../evidence/ui/unit35-paged-card/run.sh) |
| [36](history/ui/unit36-paged-unknown.md) | 区分磁盘上已有启动与浏览器窗口尚无启动；本步声明足以补卡头，结算仍未知，恢复操作不派发。 [`declaration_only_separates_card_policies`](../lean/properties/ui/unit36-paged-unknown/Unit36/Proofs.lean#L24)、[`history_preserves_both`](../lean/properties/ui/unit36-paged-unknown/Unit36/Proofs.lean#L30) | 磁盘有启动与浏览器看不到启动分别建模。声明单独可见的情形为受控输入；不会由此推出原生分页必然产生该窗口。 | [生产日志修复器](../evidence/shared/compare-cold-repair.mjs)比较启动后的未知结果；[分页组装器](../evidence/ui/unit35-paged-card/compare-windows.mjs)比较启动可见、仅声明可见及更早历史到达时的显示。真实 Chrome 的仅声明输入是受控对照。 [复跑](../evidence/ui/unit36-paged-unknown/run.sh) |
| [37](history/gate/unit37-hook-identity.md) | 将审批、工具体入口、日志三方投影分别比较；可见字段冲突可判错配，缺少引用时判证据不足。 [`journal_cannot_decide_binding`](../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean#L48)、[`toolSet_changed_after_approval`](../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean#L150) | 给定审批、工具体和日志可判三方是否冲突；原 Host 改写身份后的工具体入口仍缺独立证据。模型证明部分日志投影不足以反推入口。 | [工具执行管线](../evidence/shared/compare-call-visits.mjs)比较正常身份下的允许/拒绝、工具体入口和最终引用。真实 Web 审批和日志提供通道证据。本轮自动审批拒绝执行包含身份改写验证的完整旧套件，原五例沿用既有报告。批准后实际改写三个字段的工具体可达性另留在 issue #2。 [复跑](../evidence/gate/unit37-hook-identity/run.sh) |
| [38](history/recovery/unit38-job-host-crash.md) | 持久注册、结算与已保存输出独立于进程内注册表和缓冲；重启后旧生产者事件无效。 [`cold_job_ignores_stale_producer`](../lean/properties/recovery/unit38-job-host-crash/Unit38/Proofs.lean#L43) | 从写入、消费游标、通知预算和崩溃还原哪些输出能保留。Job ID 与 owner 来自注册；字节预算模型限于本套 stdout、无淘汰及无额外 Job 上限的生产者。 | [Job 双冷启动](../evidence/recovery/unit38-job-host-crash/job-crash.e2e.ts)先按运行、完成、停止或大输出推导内存环和持久化片段，在热态及两次冷开分别比较输出、注册表和 follow 可用性。 [复跑](../evidence/recovery/unit38-job-host-crash/run.sh) |
| [39](history/recovery/unit39-torn-result.md) | 从完整记录前缀恢复，残行之后的记录不可见；已启动但无完整结果记未知，再次提议须取得新批准。 [`fragment_hides_arbitrary_later_rows`](../lean/properties/recovery/unit39-torn-result/Unit39/Proofs.lean#L48)、[`old_grant_does_not_authorize`](../lean/properties/recovery/unit39-torn-result/Unit39/Proofs.lean#L42) | 对合法 JSONL 事件逐字节扫描，换行才提交；给定前缀，按调用及启动序号恢复结果。任意损坏的完整行、Zstd 解码器及真实断电介质的写入顺序未做算法级证明。 | 组件差分 · [JSONL 扫描器](../evidence/recovery/unit39-torn-result/compare-framing.mjs)。系统用例。JSONL 和 Zstd 各三例；进程退出后人为构造指定的磁盘残尾。 [用例入口](../evidence/recovery/unit39-torn-result/run.sh) |
| [40](history/recovery/unit40-job-follow.md) | 按 UTF-8 字节预算淘汰旧块，计算保留区间和续读文本；游标早于最早保留位置才报告缺口。 [`trimmed_end_is_original_end`](../lean/properties/recovery/unit40-job-follow/Unit40/Proofs.lean#L23)、[`reconnect_gap_iff`](../lean/properties/recovery/unit40-job-follow/Unit40/Proofs.lean#L41) | 生成差分覆盖整块边界、未超出单块预算的输出；实时帧如何分包、通道字段和浏览器提示看 Web 用例。 | 组件差分 · [输出环](../evidence/recovery/unit40-job-follow/compare-ring.mjs)；系统用例。真实 WebSocket、Chrome 缺口提示及生产 OutputRing；差分域取整块边界。 [用例入口](../evidence/recovery/unit40-job-follow/run.sh) |
| [41](history/ui/unit41-live-pagination.md) | 将相邻旧页与实时页按序号接在窗口两端，改变到达顺序得到同一窗口，重复交付同一非空旧页无效。 [`indexed_page_and_live_commute`](../lean/properties/ui/unit41-live-pagination/Unit41/Proofs.lean#L17)、[`rereading_page_is_inert`](../lean/properties/ui/unit41-live-pagination/Unit41/Proofs.lean#L23) | 历史和新增内容来自预置轮数；漏掉相同一条的 RPC、磁盘和界面也会被拒绝。原生快照具体切在哪个序号由 Host 决定。 | [真实聊天组装器](../evidence/ui/unit41-live-pagination/compare-windows.mjs)比较旧页和实时页以两种顺序到达的三个窗口，包含相同文本但不同消息 ID。Chrome 另核对实际 RPC 和磁盘。 [复跑](../evidence/ui/unit41-live-pagination/run.sh) |

## 单元 42–52

| 单元及规格 | 可从哪些输入推导什么 | 仍靠观测或有条件的部分 | 真实 TypeScript 对照 |
| --- | --- | --- | --- |
| [42](history/turns/unit42-manual-retry.md) | 先结算的停止或供应商失败决定终态；只有可重试的失败能开新轮，重复手动续跑不重复受理。 [`recorded_retry_is_read_only_in_any_phase`](../lean/properties/turns/unit42-manual-retry/Unit42/Proofs.lean#L35) | 从原始事件推导受理、最后一步失败与可续跑的终态序号；组件差分未覆盖 RPC 去重回执、用户新轮和定时器。 | 组件差分 · [重试投影](../evidence/turns/unit42-manual-retry/compare-journal.mjs)；系统用例。受控 HTTP 超时、停止先到及 503 先到，核对请求数与消息来源。 [用例入口](../evidence/turns/unit42-manual-retry/run.sh) |
| [43](history/turns/unit43-external-stop.md) | 停止后等待外部工作排空；已落地的外部写入保留，取消结算后的迟到事件无效。 [`drained_run_ignores_late_events`](../lean/properties/turns/unit43-external-stop/Unit43/Proofs.lean#L17)、[`cancellation_does_not_undo_external_write`](../lean/properties/turns/unit43-external-stop/Unit43/Proofs.lean#L23) | 根据停止及退出事件推导排空与已写效果；外部 OS 进程何时退出、是否永远不退出不能从已有模型推导。 | [AgentLoop 与外部写入](../evidence/turns/unit43-external-stop/external-stop.spec.ts)从停止输入预测排空前的信号、挂起的结果与终态，退出后核对实际文件行和工具结果码。 [复跑](../evidence/turns/unit43-external-stop/run.sh) |
| [44](history/isolation/unit44-ptc-budgets.md) | 按字符的 JSON 字节成本取有序前缀并为终态诊断留预算；超时后的回调和文本不能进入终态。 [`prefix_cost_bounded`](../lean/properties/isolation/unit44-ptc-budgets/Unit44/Proofs.lean#L17)、[`deadline_seals_callbacks_and_text`](../lean/properties/isolation/unit44-ptc-budgets/Unit44/Proofs.lean#L38) | 正常 Node 回归按模式、期限和受控程序是否会在撤销后结束预计算诊断预算；单条文本的组件差分未覆盖多条输出、图片及真实调度时刻。 | 组件差分 · [文本账本](../evidence/isolation/unit44-ptc-budgets/compare-ledger.mjs)；系统用例。两种 Node PTC 模式；单条文本另与生产 OutputLedger 对照。 [用例入口](../evidence/isolation/unit44-ptc-budgets/run.sh) |
| [45](history/delivery/unit45-large-delivery.md) | 对完整字节串执行大小上限检查；成功交付逐字节相同，继续扩展超限文件仍被拒绝。 [`successful_download_has_exact_bytes`](../lean/properties/delivery/unit45-large-delivery/Unit45/Proofs.lean#L25)、[`extending_oversized_file_stays_refused`](../lean/properties/delivery/unit45-large-delivery/Unit45/Proofs.lean#L19) | 从输入字节和上限直接推导返回全部字节或拒绝；打开下载对话框、保存失败提示以及交付卡是否保留仍属 Chrome 用例。 | 组件差分 · [整文件读取](../evidence/delivery/unit45-large-delivery/compare-file.mjs)；系统用例。真实 Chrome 下载，4 MiB 和上限加一字节。 [用例入口](../evidence/delivery/unit45-large-delivery/run.sh) |
| [46](history/turns/unit46-stop-crash-redelivery.md) | 断线、重投、停止、排空及崩溃可交错；去重身份保持，落盘前后决定恢复未知或已取消，后来事件不能改写终态。 [`admission_bound`](../lean/properties/turns/unit46-stop-crash-redelivery/Unit46/Proofs.lean#L9)、[`terminal_settlement_survives_every_suffix`](../lean/properties/turns/unit46-stop-crash-redelivery/Unit46/Proofs.lean#L28) | 从停止、排空与崩溃的先后推导终态和结果码；日志前缀、实际 ID、来源序号及副作用均要由新旧进程观测。 | [停止与两次冷恢复](../evidence/turns/unit46-stop-crash-redelivery/stop-crash-redelivery.e2e.ts)从排空和崩溃的先后预测三个日志边界上的用户入账计数及结果码；另核对重投、ID、来源序号及物理效果。 [复跑](../evidence/turns/unit46-stop-crash-redelivery/run.sh) |
| [47](history/delivery/unit47-helper-delivery.md) | 读取显式选择文件服务来源；远端 stat 成功后断线也不能用 Host 同路径文件替代。 [`remote_failure_cannot_substitute_local_file`](../lean/properties/delivery/unit47-helper-delivery/Unit47/Proofs.lean#L15)、[`disconnect_after_stat`](../lean/properties/delivery/unit47-helper-delivery/Unit47/Proofs.lean#L19) | 在读取前根据文件来源、源字节摘要和断线日程预测结果；实际 SSH 握手、helper PID 和调用次数只能观测。SSH 限本机回环。 | [真实辅助进程和 SSH 文件提供方](../evidence/delivery/unit47-helper-delivery/compare-helper.mjs)逐次比较 stat 后正常读取或断开时的实际来源及返回摘要。Web 全链路另覆盖本机管道和回环 SSH。 [复跑](../evidence/delivery/unit47-helper-delivery/run.sh) |
| [48](history/delivery/unit48-desktop-handoff.md) | 先按交付槽发起打开，再按实际路径关联应用回执；槽不存在不会产生回执。 [`wrong_receipt_preserves_pending`](../lean/properties/delivery/unit48-desktop-handoff/Unit48/Proofs.lean#L18)、[`missing_slot_cannot_produce_receipt`](../lean/properties/delivery/unit48-desktop-handoff/Unit48/Proofs.lean#L21) | 根据原始文件路径、摘要和请求槽位预生成可交接的文件。Launch Services 是否列出应用、它是否真的接收并读完由独立接收器确认。 | [生产文件服务和 HTTP 路由](../evidence/shared/compare-delivery.mjs)比较不同文件顺序、空列表、重复打开和缺失槽位的 HTTP 状态，以及交给打开回调的路径和字节摘要。Launch Services 回执由真实应用验证。 [复跑](../evidence/delivery/unit48-desktop-handoff/run.sh) |
| [49](history/gate/unit49-tool-contract.md) | 组合可见性和调用关卡；给出获准后进入工具体的充要条件。父或根改变时绑定不同，成功结算不足以决定是否进入工具体。 [`granted_entry_iff`](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean#L58)、[`settlement_cannot_decide_entry`](../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean#L77) | 普通契约有真实访问序列。固定视图的父 token 和根 ID 两条定理均有对应快照的选择器差分；完整审批到工具入口仍是源码推导。单元 37 的 issue #2 单独排除。 | 组件差分 · [关卡与作用域](../evidence/gate/unit49-tool-contract/compare.mjs)；定向探针。复用单元 1、2 的生产探针，7 个不同输入，10 次语义对照。 [用例入口](../evidence/gate/unit49-tool-contract/run.sh) |
| [50](history/isolation/unit50-ptc-network.md) | 先判工作进程的套接字权限，再判代理对资源的授权；两跳都通才可向指定服务交付。 [`forwarding_uses_only_configured_destination`](../lean/properties/isolation/unit50-ptc-network/Unit50/Proofs.lean#L13) | 给定部署规则、端点和资源可推导两跳归宿；实际内核权限、代理进程的转发与目的服务可达性只在指定 Seatbelt 部署实测。 | [Seatbelt、代理和目的端](../evidence/isolation/unit50-ptc-network/ptc-network.spec.ts)用同一实际端口、地址、资源路径预测两跳请求计数与 worker 响应；三个部署用例各自启动独立服务。 [复跑](../evidence/isolation/unit50-ptc-network/run.sh) |
| [51](history/isolation/unit51-ptc-admission.md) | 沙箱就绪才启动；宿主按 ID 预留回调个数及字节，按 ID 释放，重复释放不多还名额。 [`reservation_preserves_both_bounds`](../lean/properties/isolation/unit51-ptc-admission/Unit51/Proofs.lean#L28)、[`release_preserves_other_reservations`](../lean/properties/isolation/unit51-ptc-admission/Unit51/Proofs.lean#L42) | 从参数文本的实际 JSON 编码规则推导线长、名额与准入；进程确实启动、V8 参数及回调进入次数来自运行时，模型无 RSS 上限结论。 | [Node 工作进程](../evidence/isolation/unit51-ptc-admission/ptc-admission.spec.ts)按输入文本、并发数量、字节限制和是否先释放，预测 spawn 数、实际进入的回调编号及终态。 [复跑](../evidence/isolation/unit51-ptc-admission/run.sh) |
| [52](history/approval/unit52-ptc-child-consent.md) | 父程序批准后子工具另行申请；提前答复不能预存，拒绝吸收后续事件，写入依赖有序的两次批准。 [`write_requires_ordered_consent`](../lean/properties/approval/unit52-ptc-child-consent/Unit52/Proofs.lean#L24)、[`early_child_grant_is_not_banked`](../lean/properties/approval/unit52-ptc-child-consent/Unit52/Proofs.lean#L28) | 从两次独立的批准或拒绝推导子分派及写入；真实审批 ID、落盘引用及最终文件要分别取证。 | [父子审批和文件](../evidence/approval/unit52-ptc-child-consent/child-consent.e2e.ts)分别按两次选择计算待批阶段的文件状态、会出现的审批调用及最终文件内容，在每次点击前和结算后核对。 [复跑](../evidence/approval/unit52-ptc-child-consent/run.sh) |

## 有限域差分与复跑

### 新增有限域证书

每次运行从对应检出加载生产 TypeScript，枚举域内全部输入。用实测输出构造 Lean 函数，没有兜底分支；再证明对参数类型的每个值都等于规格。原版取零补丁策略，修复版取当前基线补丁序列。单元 31 读取器在两版上沿用同一日志格式。源码、基线、环境假设和实际进程崩溃的证据分开记录。[证书驱动](../evidence/shared/runtime_certificates.py) · [信任基础](TRUST-BASE.md)

| 单元与证书 | 每个基线的完整输入域 | 证书核对的观测 |
| --- | --- | --- |
| 4 `ToolIdentity` 与 `ExecutionFields` | 两版各 256 组名称和参数动作，加 12 个槽位 × 16 种阶段组合。 | 第一组对照工具体、日志、观察者与结果。第二组逐阶段记录对同一槽位的同值写入，验证信号在结算前可写。漏掉后置替换或父 token 的触发条件均被内核拒绝。[规格](../evidence/shared/certificates/ToolIdentity.lean) |
| 31 `originalWriter` / `patchedWriter`，`originalReader` / `patchedReader` | 三种 ID，批次长度 0–3，共 40 个真实 AgentLoop 批次。读取器独立取同一域的声明与结算两个序列，最多 6 个 ID 事件，40 × 40 = 1,600 对。 | 工具体进入、日志声明、结果的有序 ID，轮次终态及生产 v4 关系读取器能否读回。空批次也是输入。每版分别删除一个输入、改错一项读回结果，Lean 均拒绝。[探针](../evidence/shared/record-batch.mjs) · [规格](../evidence/shared/certificates/Batch.lean) |
| 21 `originalRecovery` / `patchedRecovery` | 两种队列目标 × 三种崩溃位置 × 1–4 次重启。每次重启前任选是否重试，最后必重试一次。共 180 条，最长 12 步。 | 每步核对接受回执、新增行数、步队列、轮队列及用户日志中的 requestId 和 messageId。首次入队的实际 ID 是该次录制的输入。组件边界为生产命令控制器、inbox 和 closer。[规格](../evidence/shared/certificates/Recovery.lean) |
| 23 `originalAudit` / `patchedAudit` | 两个审批各先问再答，六种保序交错，各取 0–4 步前缀；两条答复各自可允许、拒绝或取消，再重启一次或两次，最多 6 步。每版 540 组输入参数，切在早期的参数组合可产生相同前缀。 | 原决定及每次生产 closer 结束之后，按日志顺序核对完整的（审批 ID，决定）列表，能发现改写与重复取消。[探针](../evidence/shared/record-approval-audit.mjs) · [规格](../evidence/shared/certificates/ApprovalAudit.lean) |
| 25 `originalFileVersion` / `patchedFileVersion` | 四种 stat 内容 × 四种 read 内容 × 六种 URL（缺失、过期、四个已知版本），每版 96 次 GET。 | 生产 HTTP 处理器的 302 目标或 200 正文字节。stat/read 来自受控提供方；同内容的 24 组是稳定读取，其余组合区分两次读取。四个 SHA-256 向量与 Lean 的摘要实现另行求值校验，版本绑定定理明确给出摘要函数的前提。[探针](../evidence/shared/record-file-versions.mjs) · [规格](../evidence/shared/certificates/FileVersion.lean) |
| 5 `sdkApproval` | 修复版 576 组。三种会话和调用 ID 布局 × 两种请求顺序 × 两请求各四种答复／取消计划 × 六种交错，每组四步。 | 注册请求、日志里的审批请求、初态及每步两条调用的决定和结果，以及实际工具执行者。比较完整 SDK JSON。两版的四步审批决定另由原有 576 条回放检查。[SDK 探针](../evidence/approval/unit5-approval-binding/probe.ts) · [规格](../evidence/shared/certificates/Sdk.lean) |

### 单元 9–13 的逐步差分

每条序列先只把输入发给 Lean 的计算入口，再把同一序列交给生产组件。每完成一个事件便比较当步状态和返回结果，差异会定位到序列和步号。单元 10–12 的审核文本及人工答复由夹具提供。预设选择、审核路由、取消、工具分派、日志和工具体调用均来自真实 Web Host。

| 单元 | 事件和观测边界 | 序列 | 逐步比较 |
| --- | --- | ---: | ---: |
| [9 · Gateway](../evidence/approval/unit9-web-approval/compare-gateway.mjs) | 两个请求，交换发起和答复顺序，各自允许或拒绝；在每个边界断开重连，也覆盖离线时新增请求及对旧卡答复。生产 Gateway 的进程内流与 PendingApproval 给出连接、待办、每卡可答性和各调用实际收到的决定。 | 160 | 944 |
| [10 · 切换 Auto](../evidence/shared/review-traces.e2e.ts) | 初次人工审核期间或其后切换，保留 Workspace Write 作为对照；Auto 允许、转人工、停止三个分支。 | 5 | 30 |
| [11 · Auto 重载](../evidence/shared/review-traces.e2e.ts) | 在审核挂起时或完成后卸载，卸载期间和重新启用后分别分派，显式重选 Auto，最多两次重载。卸载挂起审核时，先等旧 signal 中止才释放提供方答复。 | 4 | 35 |
| [12 · 工具移除](../evidence/shared/review-traces.e2e.ts) | 在受控工具审核期间或完成后移除注册，随后分别保留或撤回真实 session-projection 服务。核对每个工具体的实际进入次数，以及挂起调用和轮次的结算。 | 4 | 24 |
| [13 · 受理与领取](../evidence/turns/unit13-prompt-dedup/compare-admission.mjs) | 同文同 ID 或不同 ID 的两个 RPC，交换发起及准备完成顺序，在两次完成之间插入领取、移除、重建缓存或重试；另从无效附件开始枚举最多三次后续操作。读同一内存日志重建控制器时保留原队列。 | 204 | 1,010 |

五项组件差分合计 **377 条序列、2,043 次逐步比较**。单元 13 另有 **2 条 Chrome 序列、6 次逐步比较**，使用同一 requestId 和新的传输 RPC ID。首个回执在浏览器收取前被截断，分别在工具放行前、完成后重试。每一步核对 Host 回执、浏览器请求失败事件、入队与用户消息数、成功工具结果及文件实际追加行数。这里丢失的是该 HTTP 请求的响应；WebSocket 断线属于单元 9 的用例。这两条已计入单元 13 原有的五条 Chrome 用例。

### 单元 15–18 的逐步差分

| 单元及真实 TypeScript 入口 | 同一组输入与每一步的比较字段 | 序列 | 步骤 |
| --- | --- | ---: | ---: |
| [15 · Gateway](../evidence/approval/unit15-approval-recovery/compare-replies.mjs) | 两个窗口各自保存答复，交换先答窗口、审批项和决定；在首答前后重连或重投。每步比较两窗可见的待办、Host 待办数、回执及各请求的结算记录。 | 32 | 344 |
| [16 · Auto 审核](../evidence/shared/review-traces.e2e.ts) | 在真实 Web Host 挂起每次审核，分别释放超时、供应商错误、无效 JSON、非法风险与决定组合、有效拒绝和允许。逐次核对错误码、两个调用各自的审核与审批、结果顺序和工具体次数。 | 9 | 41 |
| [17 · 工具执行管线](../evidence/turns/unit17-stop-boundary/compare-pipeline.mjs) | 在放行守卫、进入工具体、返回结果的前后插入一次或两次停止，并运行无停止对照。每步核对是否已进入包装器、工具体效果计数、取消信号以及实际返回码。 | 15 | 69 |
| [18 · 重试调度器](../evidence/turns/unit18-model-stream-retry/compare-retry.mjs) | 重试预算取 0–3，注入可重试与不可重试错误，推进时钟、在等待期间停止或跨入下一步。逐事件比较生产插件登记与启动的步骤号、重试次数及监听器结果。内存日志使用插件注册的生产投影。 | 50 | 210 |
| [17 · Chrome 停止边界](../evidence/turns/unit17-stop-boundary/stop-boundary.e2e.ts) | 在待批、已批未分派、Bash 已写入及提供方流挂起时停止，再释放迟到的答复、文本或工具块。每步核对文本前缀、审批、信号、目标与后续文件、结果及轮次结束原因。 | 5 | 22 |
| [18 · Chrome 与本机 SSE](../evidence/turns/unit18-model-stream-retry/model-stream-retry.e2e.ts) | 逐个放行 HTTP 响应，观察已完整和仍未完整的工具块，再断流、重试、停止或截断。每步核对活跃缓冲、模型收到的用户与工具历史、重试事件、已提交调用、结果、文件效果和终态。 | 7 | 39 |

四项专项组件共 **106 条序列、664 步**。后两行把相同输入的逐步比对接到原有 Chrome 用例，另有 **12 条序列、61 步**，已包含在 15–18 的 22 条 Chrome 回归中。单元 15 的 Gateway 对仍在线窗口的迟到答复返回成功，对旧连接上的审批答复重投返回 `gateway/internal`。两者都保留首个决定和另一审批的状态。单元 16 中，技术失败以 `AUTO_REVIEW_FAILED` 结束该调用；有效拒绝在 `ask` 策略下等待人工决定，在 `never` 下直接结算。单元 18 的真实 Chrome 用例采用每步一次重试预算，0–3 的范围来自独立调度器测试。

### 其他组件的有限输入域

| 单元 | 相同输入分别交给 Lean 与 TypeScript | 比较的输出 | 通过 |
| --- | --- | --- | ---: |
| [14](../evidence/turns/unit14-queue-claim/compare-claims.mjs) | 两个队列初始长度各 0–3，步骤、轮次边界序列长度 0–4 | 生产 ReactLoopInbox 每次领走的批次及两个剩余队列 | 496 |
| [31](../evidence/agents/unit31-same-turn-calls/compare-readback.mjs) | 三种 ID，声明和完成序列长度各为 0–3，取笛卡尔积 | v4 关系读取器是否接受 | 1,600 |
| [35/36](../evidence/ui/unit35-paged-card/compare-windows.mjs) | 两次调用，跨轮或跨步，同 ID 或不同 ID，五种结果与可见启动组合，一次加载、两页切分、三阶段及仅有其他调用历史的受控窗口 | 生产组装器每页后的所有已结算根卡片：顺序、轮次、ID、名称、参数、状态和值 | 172 |
| [39](../evidence/recovery/unit39-torn-result/compare-framing.mjs) | 固定三条合法记录含多字节字符与转义换行，遍历每个字节截断点，三种分块 | 生产 JSONL 扫描器处理的字节数、最后提交的边界和完整事件数；另比 10 组中间坏行及 EOF 对照 | 940 |
| [40](../evidence/recovery/unit40-job-follow/compare-ring.mjs) | 0–3 个 ASCII、汉字或 emoji 块，容量 4–12 字节，遍历各块边界 | 最早位置、下一游标、缺失标志及全部续读文本 | 1,278 |
| [42](../evidence/turns/unit42-manual-retry/compare-journal.mjs) | 12 种消息条件、最多两个尝试/重置事件、9 个终态，另加终态后的事件并检查每个不同前缀 | 生产 continuation 投影的用户受理标志、失败标志和可续跑的终态序号 | 1,576 |
| [44](../evidence/isolation/unit44-ptc-budgets/compare-ledger.mjs) | 七种字符，文本长度 0–2，29 种预算，三种终态诊断 | 单条文本经 JSON 转义和诊断预留后实际保留的内容 | 4,959 |
| [45](../evidence/delivery/unit45-large-delivery/compare-file.mjs) | 字节取 0、127、255，长度 0–4，整文件上限 1–4 | 生产 WorkspaceFiles 服务读取本地文件的完整字节，或精确的超限错误 | 484 |

这八组合计 **11,505** 次同输入比较，另有单元 49 的 7 个不同输入、10 次备选语义对照。分页组只生成每个调用各一次声明、至多一次可见启动及一次结果，两次调用在不同步骤或轮次顺序完成。供单元 30–36 复用时，其证据仅限该 UI 层，无法代替 Host 崩溃或审批测试。

### 19–52 初审的补充核验

新增独立组件驱动共 **445 组输入**。同一输入先发给 Lean，再运行生产入口。多步操作比较按事件顺序排列的状态或返回值。三项日志修复共用一个驱动，按不同模型和输出字段分开计数。

| 比较入口 | 组数 | 输入域和比较字段 |
| --- | ---: | --- |
| Job 注册表 | 16 | 两个并发任务、消费和观察、一个先结束、结束后写入。每步比较两份状态、两份输出和当前读到的增量。 |
| 浏览器助手流 | 108 | 重开游标 0–2、外来或错序帧、重复结算记录、三种结束方式、切走会话。逐次比较发布、重建、替换及退役动作。 |
| 冷恢复 | 7 + 25 + 14 | 收件箱前缀、审批排列、跨步骤调用前缀。比较补回的双 ID、取消记录、错误码和来源序号；截断已补出的序列再运行生产修复器，检查只补余项。 |
| 文件读取、媒体版本及桌面路由 | 6 + 24 + 36 | 两个真实工作目录、四种文件内容、版本请求、重复和无效槽位。打开回调记录收到的路径及实际文件摘要。 |
| 已认证主体的策略决定 | 4 + 31 | 两类主体、共享或不共享，以及最多四次指定共享状态后的 job/follow 决定。这里只调用决策接口。 |
| 工具身份 | 8 + 8 | 两个会话、两个 ID、允许及拒绝。分别在守卫和前置策略拒绝，核对真实调用阶段、工具体结果及对象身份。 |
| 父通知、并发兄弟调用 | 12 + 26 | 按已结束的子轮次构造真实结算消息；在真实管线中以同一调用 ID 启动两次，互换完成顺序并插入一次或重复停止。 |
| 聊天历史窗口 | 108 | 旧页、初始尾页和实时消息各取 1–3 条，控制到达先后，另测所有消息文本相同。每次比较完整有序窗口。 |
| 远端文件提供方 | 12 | 两份 Host 内容、三份辅助进程内容和两种连接结局。操作使用本机管道、生产 RPC、单独 helper 进程及真实文件。 |

164 条通过的原系统回归中，19、20、22、27–30、32、38、43、46、50–52 占 56 条。其中的系统检查点使用实际调用树、独立进程写入、浏览器输出或磁盘字段。Job ID、内核调度、网络报文、浏览器的页切点等由运行产生；表中说明怎样将这些观测与输入推导的结论对应。单元 32 的分步用例还校正了新预测中的一个错误。夹具对 ARG_BETA 抛出 RESULT_BETA，因此实时、冷开和刷新时均应显示错误状态并保留这个值。初审统计的定理是 Lean 模型中的命题，系统测试和组件比较将这些规格与工作区中的具体实现联系起来。

从仓库根目录复跑时，先准备已锁定的 Lean、上游检出及 Node 依赖。

```sh
python3 evidence/shared/check-lean-models.py
sh evidence/shared/check-component-diffs.sh
sh evidence/shared/run-review-traces.sh --reporter verbose
```

每行的“复跑”或“用例入口”执行该单元的系统链路，使用本地 Chrome、回环服务和临时目录。单元 50、51 需要 macOS Seatbelt；单元 48 需要 macOS 桌面。单元 47 的 SSH 全链路按其报告设置测试依赖。

证明检查遍历各模块的已编译定理及其传递依赖，只接受 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound`。真实系统的其他用例走各行的运行入口，单元 40 的浏览器用例另见[屏幕回归](../evidence/recovery/unit40-job-follow/run-screen.sh)，单元 47 的 SSH 依赖见[运行说明](history/delivery/unit47-helper-delivery.md)。

模型定理可推广到各自行中指定的输入或事件序列。把定理用于某个部署，仍需该实现遵守模型的事件来源、身份、持久化和环境前提。系统用例覆盖列出的交错；生成式组件差分的穷举限于表中取值。原 Host 在可信插件实际改写身份后的工具体可达性、Windows Desktop 部署和异机 SSH 均未由本轮实验证实。

### A 档探针协议（smh a1f8d71）

九份域配置在修复版固定检出上各运行两次，分别位于探针调整前后。逐配置比较 smh 报告的输入数和完整 results 节，两次相同。单元 1 的 strict 模型仍有 8,820 个已登记差异，单元 3 的 strict 模型仍有 2,640 个。两者均使用既有 baseline。以下输入数只统计每份配置的一次运行。

| 单元 | 1 | 2 | 3 | 4 扩展 | 4 身份 | 5 | 7 | 8 | side |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 有效输入 | 21,000 | 89,063 | 7,488 | 256 | 16 | 576 | 24 | 80 | 32 |

异常只报类名。smh 要求域配置将 `compareErrors: true` 写在 domain 文件中，录制 cases 则写在配置顶层。单元 1 的 null 表示不挂载审批服务，缺少 agent 时省略该实参。单元 2 的 null 表示省略 allow 或 deny，显式空名单另计。单元 3、4、5、7、8 和 side 的域没有可省略的实参。单元 4 身份域的 null 是实际 JSON 参数值。单元 6 使用独立 Node 进程测试，没有 smh 域配置。

九个探针入口共用逐行读写函数。每次应答等待 stdout 的写入回调后才进入下一个输入。总检查使用 smh 的 subject runner 验证第二例挂起时，第一例的 TypeError 已经收到。[实现](../evidence/shared/probe-stream.mjs) · [超时对照](../evidence/shared/check-probe-stream.py)

### A 档独立规格判据

以下是 a1f8d71 的原始拒绝数。每个数字的分母都是对应版本真实 TypeScript 的输入数。检查按输入身份、相关字段和结果确认已登记的例外，原始报告保留全部拒绝。

| 单元及读法 | 每版输入 | 原版 2e39e70 | 修复版 254a15c |
| --- | ---: | ---: | ---: |
| 1 Q1 分派时查找 / 提前拒绝 | 21,000 | 0 / 600 | 0 / 600 |
| 1 通用关卡规则 | 21,000 | 0 | 0 |
| 1 Q2 保留拒绝 / 取消优先 | 21,000 | 0 / 0（两种读法会分歧的情况 0 例，无法区分） | 0 / 0（两种读法会分歧的情况 0 例，无法区分） |
| 2 作用域链 / 扁平 / 父自注册工具在子视图也豁免 | 89,063 | 0 / 12,320 / 542 | 0 / 12,320 / 542 |
| 3 迟拒 / 早拒 | 7,488 | 0 / 2,640 | 0 / 2,640 |
| 4 Q3 冻结身份 / 三个 waterfall 可改写 | 256 | 170 / 39 | 0 / 0 |
| side 文档规则 / 无快照也保留准备时身份 | 32 | 0 / 6 | 0 / 6 |
| 5 A1–A3 | 576 | 0 | 0 |
| 6 S1–S3 | 27 | 0 | 0 |
| 7 S1–S4 | 24 | 0 | 0 |
| 8 N1–N4 | 80 | 0 | 0 |

Q1 的 600 个反例只涉及是否询问，原 strict 模型的 8,820 个差异还比较其他输出字段。Q2 读取审批服务写入的决定。答复者内取消时服务记录 cancelled，这个入口不能区分“已经取消但服务仍记录 rejected”的两种优先级。单元 3 的 2,640 个反例包含 2,496 个根调用和 144 个第二次子调用。后者在程序中途被隐藏或同名替换，工具体均未运行。Q3 两种读法共享的 39 个原版反例属于已知 #5。side 的 6 组由 v2 执行并渲染，文档只明确承诺带快照的调用。这些待问项不增加实现问题数。

守卫单调性、守卫次序对最终拒绝的影响、限制交集的次序无关性涉及多次运行。单个输出 judge 检查当前运行的守卫下标、作用域视图或快照等可见字段，跨输入结论由对应 Lean 定理承担。
