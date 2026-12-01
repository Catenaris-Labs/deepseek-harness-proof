# DSH 旧定理与源码的对应

目录共 83 项。正向栏涉及 165 个不同声明，反例栏涉及 11 个，其中 1 个同时出现。去重共 175 个。

已登记源码投影上的迁移证明 43 个，正向栏 39 个，反例栏 4 个。另有 132 个声明只有旧模型证明。

每条已接入声明列出可在 Lean 中核查的新定理。每行最后一栏注明输入范围、环境假设或仍缺的对应。同一定理可出现在多项性质下。

| 目录性质 | 旧定理 → 源码投影定理 | 适用范围或缺失的实现语义 |
|---|---|---|
| `gate.tool-call-gate` | `Unit1.deny_is_final` → `DshGate.deny_final`<br>`Unit1.cancel_is_final` → `DshGate.cancel_final`<br>`Unit1.guard_denial_is_final` → `DshGate.guard_final`<br>`Unit1.guards_only_narrow` → `DshGate.guard_narrows`<br>`Unit1.guard_order_irrelevant` → `DshGate.permute_guards`<br>`Unit1.ask_needs_grant` → `DshGate.ask_granted`<br>`Unit1.unknown_never_runs` → `DshGate.unknown_closed` | 单个原生调用从 prepare 到进入工具体。插件回调的返回值、取消时点和 wrapper 是否向下调用由输入给出。 |
| `gate.visibility` | `Unit2.own_wins` → `DshVisibility.own_first`<br>`Unit2.restrict_narrows` → `DshVisibility.narrow`<br>`Unit2.restrict_order` → `DshVisibility.order`<br>`Unit2.snap_sound` → `DshVisibility.snapshot_sound` | 每个名字分别证明。覆盖实现采用的 chain 查找，两个模拟作用域和注册对象身份。其他候选查找策略只存在于旧模型中。 |
| `gate.ptc` | `Unit3.only_run_code_runs_programs` → 仅模型<br>`Unit3.unbound_never_runs` → 仅模型<br>`Unit3.hidden_echo_never_runs` → 仅模型<br>`Unit3.aborted_never_runs` → 仅模型<br>`Unit3.missing_child_consent_prevents_perform` → 仅模型 | 缺少 run_code 创建执行环境、绑定表解析、子调用重新进入工具关卡的组合证明。 |
| `gate.args` | `Unit4.ran_as_logged` → `DshIdentity.as_logged`<br>`Unit4.ran_as_sent` → `DshIdentity.as_sent`<br>`Unit4.observed_as_logged` → `DshIdentity.observed` | 仅独立冻结补丁。在 echo 夹具的普通属性赋值、分离后的 JSON 和冻结语义下连接执行、日志、观察者；干净调用正常完成是输入条件。 |
| `gate.tool-removal` | `Unit12.disposed_turn_stays_closed` → 仅模型 | 还需把卸载之前的工具快照、卸载之后的 resolve 及并发中的调用绑定到同一次 turn。 |
| `gate.call-identity` | `Unit26.accepted_row_binds_execution_and_audit` → 仅模型 | 还需连接批处理中分配的调用身份、执行器收到的对象和持久化的日志行。 |
| `gate.hook-identity` | `Unit37.journal_cannot_decide_binding` → 仅模型<br>`Unit37.Attribution.Native.toolSet_changed_after_approval` → 仅模型 | 还需刻画钩子替换工具绑定的时点，以及两次执行在日志投影下何时不可区分。 |
| `gate.tool-contract` | `Unit49.BodyEntry.granted_entry_iff` → `DshGate.granted_entry`<br>`Unit49.BodyEntry.settlement_cannot_decide_entry` → 仅模型 | 已连接正常原生调用获准后进入工具体的充要条件，沿用 Unit1 的询问和许可观察。由结算结果无法反推进入工具体的性质还缺结算字段的源码对应。 |
| `gate.side-lookup` | `Side.judge_none_iff` → 仅模型 | 定理的主体是证据检查器对输入轨迹的判定。须另立 DSH 产生的轨迹满足该检查器的定理。 |
| `isolation.sandbox-failure` | `Unit6.restricted_fault_never_runs` → 仅模型<br>`Unit6.restricted_fault_stays_closed` → 仅模型<br>`Unit6.wrapped_spawn_requires_preparation` → 仅模型 | 缺少准备沙箱、故障或异常以及调用 spawn 的顺序和进程接口契约。 |
| `isolation.session-isolation` | `Unit7.other_session_unchanged` → 仅模型<br>`Unit7.last_revocation_denies` → 仅模型<br>`Unit7.denied_preserves_content` → 仅模型 | 缺少会话身份到文件权限表的映射，以及撤销后写操作对内容的影响。 |
| `isolation.network-isolation` | `Unit8.connection_iff_authorized` → 仅模型<br>`Unit8.removing_ports_never_widens` → 仅模型<br>`Unit8.rejected_admission_never_spawns` → 仅模型 | 缺少端口允许表从策略到启动参数再到内核连通性的语义。 |
| `isolation.web-identity` | `Unit24.owner_reply_is_bound_to_the_issuing_peer` → 仅模型<br>`Unit24.viewer_file_response_is_independent_of_file_content` → 仅模型 | 缺少 gateway 的连接身份、owner 授权和文件响应体之间的跨请求对应。 |
| `isolation.revocation` | `Unit25.snapshot_binds_but_split_read_can_violate` → `DshMedia.binds`<br>`Unit25.two_snapshot_reads_at_same_url` → `DshMedia.same_url` | 两个版本的 GET 版本分支与响应内容。前提是已授权的文件读取成功，哈希被视为函数。 |
| `isolation.ptc-budgets` | `Unit44.prefix_cost_bounded` → 仅模型<br>`Unit44.deadline_seals_callbacks_and_text` → 仅模型 | 回调计数只覆盖在途调用数和字节数。累计输出账本和截止时间触发后的封闭性还需时钟、流和异步回调的对应。 |
| `isolation.ptc-network` | `Unit50.forwarding_uses_only_configured_destination` → 仅模型 | 缺少目的地址解析、实际转发以及失败处理的组合，对端和网络要给定契约。 |
| `isolation.ptc-admission` | `Unit51.reservation_preserves_both_bounds` → `DshReservations.within_budget`<br>`Unit51.release_preserves_other_reservations` → `DshReservations.other_stays` | 真实工作线程的预算检查与 finally 扣减。用新身份区分同时在途的回调，计数限于 JS 精确整数范围。 |
| `approval.approval-binding` | `Unit5.execution_requires_approval` → 仅模型<br>`Unit5.replay_no_ungranted_approval` → 仅模型<br>`Unit5.cancelled_stays_cancelled` → 仅模型 | 缺少服务端登记请求、收到答复、核对调用身份和交付执行结果的对应。 |
| `approval.web-approval` | `Unit9.rejected_request_stays_closed` → 仅模型 | 缺少 gateway 绑定的连接、审批卡状态、拒绝后异步答复不再生效的对应。 |
| `approval.auto-review-switch` | `Unit10.cancelled_slot_absorbs_future_turn_events` → 仅模型 | 缺少自动审查订阅切换、取消信号和后来 turn 事件的时序对应。 |
| `approval.auto-review-reload` | `Unit11.old_reply_after_any_reload` → 仅模型 | 缺少热重载前后请求的代际身份与异步 continuation 的对应。 |
| `approval.approval-recovery` | `Unit15.arbitrary_replies_settle_at_most_once` → 仅模型 | 缺少网络重连、重复回复与待定 Promise 首次完成的对应。 |
| `approval.auto-review-failure` | `Unit16.failed_call_leaves_later_review_and_dispatch_available` → 仅模型 | 缺少审查抛错后的清理路径与下一次请求仍可调度的对应。 |
| `approval.approval-host-crash` | `Unit23.restart_resolves_each_pending_ask` → `DshClosers.pending_closed`<br>`Unit23.recovery_is_idempotent` → `DshClosers.twice` | 同一打开 turn 内跟踪一个审批 ID。扫描任意审批日志并比较两版取消行，按 ID 不复用时证明再次关闭保持状态。 |
| `approval.ptc-child-consent` | `Unit52.write_requires_ordered_consent` → 仅模型<br>`Unit52.early_child_grant_is_not_banked` → 仅模型 | 缺少多层工具从申请、接收同意到实际写入时的逐层执行轨迹。 |
| `turns.prompt-dedup` | `Unit13.repeated_delivery_never_inserts_or_executes_twice` → 仅模型 | 收件箱桥采用外部收据观测。还需把真实控制器的请求 ID 表、重试和写入队列连起来。 |
| `turns.queue-claim` | `Unit14.any_interleaving_claims_at_most_once` → 仅模型<br>`Unit14.draining_preserves_fifo` → 仅模型 | 缺少多个领取者在 await 前后对同一队列的所有可行交错，以及普通队列的 FIFO 对应。 |
| `turns.stop-boundary` | `Unit17.stopped_trace_preserves_delivered_prefix` → 仅模型 | 缺少停止信号、向模型发送前缀和已提交历史的共同时间顺序。 |
| `turns.model-stream-retry` | `Unit18.a_committed_batch_runs_at_most_once` → 仅模型 | 缺少流中断重试、批次提交点和工具请求计数的对应。 |
| `turns.manual-retry` | `Unit42.recorded_retry_is_read_only_in_any_phase` → 仅模型 | 缺少控制器各阶段对旧收据的识别和只读返回路径。 |
| `turns.external-stop` | `Unit43.drained_run_ignores_late_events` → 仅模型<br>`Unit43.cancellation_does_not_undo_external_write` → 仅模型 | 缺少取消后异步返回、已发生的外部写入以及工具结束行的关系。 |
| `turns.stop-crash-redelivery` | `Unit46.admission_bound` → 仅模型<br>`Unit46.terminal_settlement_survives_every_suffix` → 仅模型 | 缺少领取和提交之间的取消窗口、停止事件与冷启动日志的组合。 |
| `recovery.tool-job-results` | `Unit19.all_completed_results_follow_submission_order` → 仅模型<br>`Unit19.consuming_one_job_preserves_other_jobs` → 仅模型 | 缺少并发执行、按提交顺序归集结果、按身份消费作业的关系。 |
| `recovery.result-stream-recovery` | `Unit20.contiguous_tail_converges_without_loss_or_duplication` → 仅模型<br>`Unit20.projected_reply_at_settlement` → 仅模型 | 缺少序号缺口、重连和流完成时的增量到最终消息的对应。 |
| `recovery.host-crash-recovery` | `Unit21.claimed_prompt_after_crash` → `DshClosers.claimed_after_restart`<br>`Unit21.repeating_recovery_is_idempotent` → `DshClosers.restart_idempotent` | 普通本地用户消息携带 RPC 身份时，比较两版冷启动、重复提交和下一次正常领取。另证明待修工具按 Map 顺序投影的 turn 幂等，并由源码末行证明再次关闭不额外追加日志。对外部已提交日志的产生过程有假设。 |
| `recovery.call-restart` | `Unit32.rejected_history_accepts_valid_followup` → 仅模型<br>`Unit32.recovered_steps_keep_two_cards` → 仅模型 | 缺少拒绝的历史如何接收后续事件，以及两张工具卡如何由重放产生。 |
| `recovery.interrupted-step` | `Unit33.every_planned_unknown_has_unsettled_source` → `DshSettlement.emitted_has_start` | 对普通批处理写出的结果，证明按序号与按 (turn, step, callId) 识别同一开始记录。输入为按声明顺序排列的持久开始记录，序号和出现键分别标识唯一开始记录，当前 step 已开始的调用可与先前 step 复用 ID。未开始、无源结果和其他生产者超出该桥范围。 |
| `recovery.unstarted-step` | `Unit34.missing_start_separates_head_policies` → 仅模型<br>`Unit34.repaired_head_matches_projection` → 仅模型 | 缺少合成开始行、工具声明与 UI 投影两端的对应。 |
| `recovery.job-host-crash` | `Unit38.cold_job_ignores_stale_producer` → 仅模型 | 冷启动的关闭行已覆盖。旧 producer 的迟到回调与重建作业状态的隔离还需证明。 |
| `recovery.torn-result` | `Unit39.fragment_hides_arbitrary_later_rows` → 仅模型<br>`Unit39.old_grant_does_not_authorize` → 仅模型 | 缺少 JSONL 字节追加、末行截断、解码和随后可见审批的对应。 |
| `recovery.job-follow` | `Unit40.trimmed_end_is_original_end` → `DshRing.retained_end`<br>`Unit40.reconnect_gap_iff` → `dsh_reconnect_gap` | 覆盖丢失标志和绝对结束偏移量。实际单个过大块保留 UTF-8 后缀，旧模型可丢弃整块；只在结束位置上证明两者相等。 |
| `agents.concurrent-lineage` | `Unit27.chain_links_every_level` → 仅模型<br>`Unit27.accepted_run_separates_shared_id_results` → 仅模型 | 缺少嵌套执行的祖先身份和并发调用结果寻址的对应。 |
| `agents.sibling-agents` | `Unit28.mailbox_replay` → 仅模型<br>`Unit28.replay_routes_to_child` → 仅模型 | 缺少真实的子会话路由、邮箱投递和重放顺序。 |
| `agents.sibling-cancel` | `Unit29.both_schedules_report_only_sibling_value` → 仅模型 | 缺少取消其中一个子会话时，两个生产者以不同顺序返回的轨迹。 |
| `agents.child-rewake` | `Unit30.stale_return_preserves_new_slot` → 仅模型<br>`Unit30.reused_call_renders_cancel_then_success` → 仅模型 | 缺少复用调用 ID 之后的执行身份、迟到消息处理和 UI 卡片索引的跨层对应。 |
| `agents.same-turn-calls` | `Unit31.original_batch_readable_iff_unique` → 仅模型<br>`Unit31.occurrence_keys_separate_both_rows` → 仅模型 | 缺少批次接收重复 ID 的策略、写盘与读回以及按出现位置建卡之间的对应。 |
| `ui.paged-card` | `Unit35.loading_pages_equals_loading_them_together` → 仅模型<br>`Unit35.declaration_needs_republication` → 仅模型 | 缺少分段历史载入、声明到结果的关联和装饰卡片重新发布的对应。 |
| `ui.paged-unknown` | `Unit36.declaration_only_separates_card_policies` → 仅模型<br>`Unit36.history_preserves_both` → 仅模型 | 缺少仅有声明时两种显示策略和真实渲染事件的对应。 |
| `ui.live-pagination` | `Unit41.indexed_page_and_live_commute` → 仅模型<br>`Unit41.rereading_page_is_inert` → 仅模型 | 缺少分页合并与实时事件共享的序号索引，以及客户端重复载入同页时的状态对应。 |
| `delivery.file-delivery` | `Unit22.distinct_owners_never_share_cards` → 仅模型<br>`Unit22.cold_restart_drops_live_change_summaries` → 仅模型 | 缺少交付卡所有者的身份映射以及重启时临时变更摘要的处置。 |
| `delivery.large-delivery` | `Unit45.successful_download_has_exact_bytes` → `DshDownload.exact_bytes`<br>`Unit45.extending_oversized_file_stays_refused` → `DshDownload.extension_refused` | 本地提供方正常读取的字节数和内容。按序输入 Node Buffer，抽象 Buffer.concat、可读流及文件系统，stat 长度与文件一致。 |
| `delivery.helper-delivery` | `Unit47.remote_failure_cannot_substitute_local_file` → 仅模型<br>`Unit47.disconnect_after_stat` → 仅模型 | 缺少远程提供方选择、断线异常和本地回退策略的对应。 |
| `delivery.desktop-handoff` | `Unit48.wrong_receipt_preserves_pending` → 仅模型<br>`Unit48.missing_slot_cannot_produce_receipt` → 仅模型 | 缺少桌面打开请求、交付槽和桌面进程发回实际路径的对应。 |
| `model.approval-decided` | `Model.Liveness.pending_approval_decided` → 仅模型<br>`Model.Liveness.decision_is_final` → 仅模型<br>反例 `Model.original_leaves_ask_open` → `DshClosers.original_approval`<br>反例 `Model.Liveness.original_restart_leaves_approval_pending` → `DshClosers.original_pending` | 旧版冷启动保留待定审批已连接。完整正向性质同时覆盖答复、停止及其他所有会话事件。 |
| `model.batch-readback` | `Model.reject_entire_duplicate_batch` → 仅模型<br>反例 `Model.original_duplicate_breaks_readback` → 仅模型 | 缺少批次去重或整批拒绝从入口延伸到 JSONL 解码的对应。 |
| `model.cards-by-occurrence` | `Model.occurrence_preserves_both` → 仅模型<br>`Model.stale_suffix_preserves_new_occurrence` → 仅模型<br>反例 `Model.raw_key_overwrites_first` → 仅模型<br>反例 `Model.reused_card_rows` → 仅模型 | 缺少真实事件索引从创建、复用到接收旧结果的完整关系。 |
| `model.consent-levels` | `Model.ordered_grants_enable_write` → 仅模型<br>`Model.missing_level_blocks_write` → 仅模型 | 缺少多级 PTC 授权栈和最后一次写入的事件对应。 |
| `model.delivery-bytes` | `Model.opened_bytes_come_from_manifest` → 仅模型<br>`Model.revoke_and_replace` → 仅模型 | 缺少清单槽、撤销、文件替换及已打开文件句柄的组合语义。 |
| `model.execution-identity` | `Model.frozen_dispatch_agrees_with_journal` → `DshIdentity.dispatch_bound`<br>反例 `Model.original_dispatch_can_disagree` → 仅模型 | 独立冻结补丁，限定真实可写性描述符控制的普通 name、arguments 赋值。原版反例仍只有旧模型证据。 |
| `model.interleavings` | `Model.runner_after_trace` → 仅模型<br>`Model.ports_after_event` → 仅模型<br>`Model.tokens_after_trace` → 仅模型<br>`Model.admission_reads_directory` → 仅模型 | 需要把真实调度对运行者、端口和凭据目录的交错读写映射到共享状态。 |
| `model.await-commutes` | `Model.AwaitWindow.window_without_stop_linearizes` → 仅模型<br>`Model.AwaitWindow.admission_retry_admits_once` → 仅模型 | 缺少 await 前后状态变更与单一原子操作可线性化的证明。 |
| `model.cancel-keeps-claimed` | `Model.AwaitWindow.restoring_cancel_linearizes` → 仅模型<br>`Model.AwaitWindow.restoring_cancel_is_cancel_before_claim` → 仅模型<br>反例 `Model.AwaitWindow.stop_in_window_loses_target` → 仅模型<br>反例 `Model.AwaitWindow.stop_in_window_not_linearizable` → 仅模型 | 缺少真实取消事件与领取操作之间的调度对应，恢复扫描单独成立不足以推出该性质。 |
| `model.job-lifetime` | `Model.job_outlives_stop` → 仅模型<br>`Model.Liveness.job_settles` → 仅模型<br>`Model.Liveness.settled_job_is_final` → 仅模型 | 关闭行有桥，还缺停止、完成和真实生产者最终退出的环境及调度契约。 |
| `model.job-settlement` | `Model.JobAudit.cold_open_settles_all` → `DshJobs.cold_open`<br>`Model.JobAudit.second_open_adds_no_settlements` → `DshJobs.second_open` | 单个所有者的任意登记、结算历史，冷启动时 retained 为空。建模 Map 键顺序，忽略结果负载。 |
| `model.joint-admission` | `Model.forwarded_iff` → 仅模型<br>`Model.write_changes_require_approved_runner` → 仅模型<br>`Model.approved_write_then_download` → 仅模型 | 需组合工具授权、文件访问和端口转发的真实操作。 |
| `model.journal-projection` | `Model.journal_projects_to_system` → 仅模型 | 需把真实事件解码及所有相关状态变更与共享系统的投影联系起来。 |
| `model.process-io` | `Model.ProcessIO.bytes_conserved` → 仅模型<br>`Model.ProcessIO.peer_at_eof_has_all_bytes` → 仅模型<br>`Model.ProcessIO.inode_survives` → 仅模型<br>`Model.DescriptorIO.retired_inode_survives` → 仅模型 | 这些命题谈论缓冲区、EOF、文件描述符和 inode。需给内核及 Node I/O 定义语义，目录没有可一对一翻译的 TS 函数。 |
| `model.prompt-delivery` | `Model.repaired_preserves_prompt` → `DshRecovery.PromptBridge.accepted_survives`<br>`Model.Liveness.accepted_prompt_delivered` → `DshRecovery.PromptBridge.delivered_after_normal_turn`<br>反例 `Model.original_loses_claim_on_retry` → `DshClosers.original_retry`<br>反例 `Model.Liveness.original_claim_never_delivered` → `DshClosers.original_suffix` | 单一请求、普通队列。提交、领取、记录、重启四类事件，收据与持久提交由驱动提供。活性另要求调度一次领取和一次记录。 |
| `model.ptc-lineage` | `Model.spawned_path_preserves_lineage` → 仅模型 | 缺少生成子执行时父路径及后续消息中身份传递的对应。 |
| `model.restart` | `Model.restart_closes_pending_and_restores_header` → 仅模型<br>`Model.restart_twice` → 仅模型 | 需把审批关闭、未启动调用补头、结果修复以及重放顺序一起连到同一会话。 |
| `model.retired-call` | `Model.stopped_occurrence_survives_reuse` → 仅模型<br>`Model.retired_suffix_has_no_command_effect` → 仅模型<br>`Model.retired_surface_refuses` → 仅模型 | 缺少已退休调用与同名新调用的隔离，以及 UI 与外部效果两个观察面的对应。 |
| `model.steer-crash` | `Model.SteerRecovery.atomic_move_survives_restart` → `DshMove.atomic`<br>反例 `Model.SteerRecovery.removed_loses_prompt_on_retry` → 仅模型 | 从 steerQueued 的单条移动记录连接到恢复扫描。单个在队列的消息，持久前缀中该行完整或缺失。底层磁盘提交原子性由环境提供。 |
| `model.stopped-call-ends` | `Model.Liveness.stopped_call_ends` → 仅模型<br>`Model.Liveness.terminal_is_final` → 仅模型 | 需连接停止后正常返回或冷启动这两个终结路径和终态吸收后续事件的语义。 |
| `model.stopped-child` | `Model.stopped_child_rejects_late_results` → 仅模型 | 需连接子代理取消、回调代际身份和对迟到回复的拒绝。 |
| `model.version-link` | `Model.send_after_replace` → `DshMedia.replaced` | 在旧版已取元数据、新版已读快照后发生替换。旧元数据令牌映射到模型中的同一版本标识，外部文件读取为输入。 |
| `regression.duplicate-batch` | `BatchCertificate.frame` → 仅模型 | 需在两版批次入口、序列化和读回全部建立关系后才能证明补丁的作用范围。 |
| `regression.cold-restart` | `Model.quiet_iff_restart_unchanged` → 仅模型<br>`Model.recovery_frame` → 仅模型<br>`Model.recovery_replay_frame` → 仅模型<br>`RecoveryCertificate.frame` → 仅模型<br>`RecoveryCertificate.trigger_changes` → 仅模型<br>`ApprovalAuditCertificate.frame` → 仅模型 | 需同时对应两版完整恢复的审批、工具、队列和日志行，才可覆盖证书中的所有比较项。 |
| `regression.version-link` | `FileVersionCertificate.frame` → `DshMedia.versions_frame` | 在证书定义的有限负载与 URL 域中比较两版真实 GET 分支，响应投影为重定向或字节。 |
| `regression.cancel-window` | `Model.AwaitWindow.restore_frame` → 仅模型<br>`Model.AwaitWindow.restore_changes_every_window_stop` → 仅模型 | 缺少两版控制器在相同调度下遇到取消窗口时的对应。 |
| `regression.cards` | `Model.raw_rows_match_occurrence` → 仅模型<br>`Model.reused_card_rows` → 仅模型 | 缺少旧键与按出现位置分配的新键在真实 UI 更新路径上的对应。 |
| `regression.steer` | `Model.SteerRecovery.before_keeps_next_turn` → `DshMove.before`<br>`Model.SteerRecovery.inserted_keeps_next_step` → `DshMove.inserted` | 证明修复版两个可观察端点与旧定理的队列一致。旧的两行之间可能的中间态仍只在模型中。 |
| `regression.job-audit` | `Model.JobAudit.closers_only_settle_pending` → `DshJobs.only_pending`<br>`Model.JobAudit.second_open_adds_no_settlements` → `DshJobs.second_open` | 从真实冷启动扫描产生结算行。证明对任意历史只结算待定 ID，再次打开无新行。 |
| `regression.ui-commits` | `Model.raw_rows_match_occurrence` → 仅模型<br>`Unit35.own_declaration_restores_head` → 仅模型 | 需对应 UI 提交的调用键、声明出现顺序和历史分页后重建的卡头。 |
