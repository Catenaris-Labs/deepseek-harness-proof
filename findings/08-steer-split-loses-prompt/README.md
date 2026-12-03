# 问题 8：插话的日志批次被截断后，已受理的消息丢失

[Issue #8](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/8) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**现象。** 用户将一条已受理的消息从下一轮改为插入当前轮。Host 在同一次写入中先从 `next-turn` 移除它（`outcome: 'canceled'`），再以原消息 ID 插入 `next-step`。若持久化前缀只包含移除，冷启动后两个队列和用户历史都没有这条消息。首次入队记录仍在，因此原 `requestId` 重试返回 `accepted: true`，不会再入队。显式唤醒后，模型也收不到它。[插话与重试](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/api/session-controller/src/commands.ts) · [中断恢复](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/session/src/repair.ts)

| 存储及截断条件 | 冷启动观察 |
| --- | --- |
| 未压缩 JSONL | 移除前（A）保留在原队列；仅移除已落盘（B）时丢失；两条都落盘（C）时保留在下一步队列 |
| 默认 zstd，仅两条插话记录 | 对实测单块帧逐字节扫描，只恢复零条或两条 |
| 默认 zstd，同批次先有两条保留原内容的队列编辑 | 使用 48 KiB、56 KiB 两种文本填充，跨块帧都能恢复 B。移除行已完整、插入行尚未完整时，生产读取器接受该前缀。每个产生 B 的字节位置都由独立 Host 冷启动核对 |
| SQLite，每事件独占一帧 | 第一条插入前或插入后杀进程均保留原队列。事务提交后杀进程，消息在下一步队列 |

修复前的逐字节扫描含零字节和完整帧。按“小批次、48 KiB、56 KiB”排列，原版分别检查 291、341、341 个位置，九补丁版分别检查 294、343、344 个。两版产生 B 的位置数均为 0、14、15。两种大批次的明文分别为 148,666 和 173,242 字节，所有 B 都只解出了第一个块的 131,072 字节。这是两组可达样本，不能据此推断全局最小批次或实际故障概率。原版和九补丁版各有 39 组冷加载与 Lean 完全一致，包括全部 29 个 zstd B 位置、3 个完整帧对照及 7 个既有观察。

**触发条件。** 前次九补丁版录制中，两组填充高度可压缩，148,666 和 173,242 字节的明文分别压成了 342 和 343 字节的帧。按从帧首保留的字节数计，只有 324–337 和 324–338 分别产生了 B。Host 用一次 `writeFile` 追加整个帧，随后调用 `fsync`。这种大小的帧通常一次底层 `write` 就能写完。测试记录了 `writeFile` 边界，没有跟踪系统调用次数。完整写入内核后，单独杀掉 Host 不会撤回帧尾。这里“默认配置可触发”指生产解码器会接受这种截断前缀。它模拟的是 `fsync` 完成前断电或操作系统崩溃、使存储层仅持久化部分写入的情形。压缩率较低的真实内容可能形成跨多个存储页的大帧，系统故障时部分页面落盘的机会更多。本次未测量这种故障的发生率。

**与 #2 的区别。** 普通领取没有 `canceled` 标记，九补丁版会在冷启动时把尚未写入用户历史的消息放回原队列。旧插话移除带有该标记，#2 的恢复会跳过它；原版没有已领取输入恢复逻辑。原版与九补丁版因此都在 B 丢失消息。

**证据。** `./check.sh` 的 `record_steer_recovery` 在零补丁 Host 与当前十二补丁 Host 上分别运行。未压缩 JSONL、SQLite 和普通领取共 14 组；另对两条基线的默认压缩帧扫描全部字节位置，并冷加载所有 B 前缀和完整帧对照。对比 Lean 推导的两个队列、用户历史、重试回执、重新入队与唤醒后的模型请求。[双基线驱动](../../evidence/shared/check-recorded-cases.py) · [生产解码器扫描](../../evidence/shared/steer-recovery/zstd-prefix.ts) · [真实 Web Host 回归](../../evidence/shared/steer-recovery/steer-recovery.e2e.ts)

**模型。** `before_keeps_next_turn`、`removed_loses_prompt_on_retry` 和 `inserted_keeps_next_step` 分别覆盖 A、B、C。`claim_restart_depends_on_baseline` 解释普通领取对照。`repaired_preserves_prompt` 的量化范围限于领取协议，不包含插话的两个持久化事件。[插话定理](../../lean/model/Model/SteerRecovery.lean) · [领取定理](../../lean/model/Model/Recovery.lean)

**基线补丁（方案 A）。** `Agent.steerQueued(id)` 让驱动在一条必读的 `agent/inbox/moved` 记录里完成两个队列的变化。正常插话没有中间可持久化的“已删除”状态。截断前（A）或截在移动记录内部（B），消息保留在原来的 next-turn 位置；完整记录（C）恢复到 next-step，由下一次显式唤醒领取。同 ID 重试在三处都只承认首次提交。若活动已进入中止，驱动以一次同队列 splice 把唤醒消息放到 next-turn 队尾。不支持原子移动的自定义驱动返回 steer-unavailable。显式删除仍有独立含义。[补丁](../../evidence/turns/unit14-queue-claim/fix-atomic-queue-steer.diff) · [独立补丁](../../evidence/turns/unit14-queue-claim/fix-atomic-queue-steer-standalone.diff)

**修复回归。** 原版的 39 次冷打开和修复版的 10 次冷打开各自与 Lean 一致。修复版仍逐字节解码三个 zstd 帧；两组大批次都能解出只含两个编辑的前缀，这时原消息仍在 next-turn。三个帧都未解出消息脱离两个队列的前缀。全日志扫描的 `steer-split` 从原版 27 次降至修复版 0 次。单元 14 的六种编辑、移除和插话交错也通过。

**队列与 Web 的一致性回归。** 中止期间在同一条 splice 里重排消息时，Web 先按最新位置登记回执，再结算被移除的消息。两条消息均保留原附件；随后显式删除一条，只结算该条。对于跨队列移动，Host 投影、冷恢复和 Chat 取原队列中的消息。移动记录内的副本只提供消息 ID；副本即使带有其他正文、来源、附件或请求 ID，也不能改写消息或确认另一份提交。Chat 只加载了移动记录时暂缓判断来源，补入更早的历史后再从原记录解析。三个测试文件随 `./check.sh` 的修复版 Host 一起运行。[队列和冷恢复测试](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/agent-loop/tests/inbox.spec.ts) · [Web 回执测试](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/api/session-controller/tests/session-pending-submissions.client.spec.ts) · [Chat 实时、重放及分页测试](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/client/ui-chat/tests/conversation-node-definitions.client.spec.ts)

**兼容性。** 格式仍为第 4 版。用两版生产存储校验器读取同一个移动事件，原版以未知必读事件拒绝读取，修复版正常接受；原有 splice 仍按原义重放。对于升级前已经撕裂、只留下 canceled 移除的历史，缺少区分插话和用户删除的信息，补丁不猜测。inbox 投影的缓存版本升为 2，旧缓存可从日志重算。补丁包含格式确认、schema 和双语文档。队列投影、冷恢复、Web 回执和两种 UI 历史读者都处理同一条记录。SDK 的首次入队回执继续由原始插入提供。审计了生产代码里的其他 `inbox.remove` 调用：目标驱动、任务通知、调度、提醒、上下文说明和工作树通知的删除用于取消、清理或换成新内容；只有会话控制器把同一条已受理消息移到另一队列。

**复核意见。严重度中低，未报告给上游。** 两项都会丢失一条已受理的消息，同 ID 重试也无法挽回。#2 只需进程在领取后、记录用户消息前崩溃，定为中。#8 在上述两个跨块帧中需要更罕见的存储层撕裂写入，且只有很窄的截断范围会留下 B，因此定为中低。

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 14 [`q4_torn_original`](../../lean/properties/turns/unit14-queue-claim/Unit14/Spec.lean#L52)。
