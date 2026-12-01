# 用 LemmaScript 验证 dsh 的收件箱恢复判断

一条消息从队列删除，可能是 agent 领取了它，也可能是用户明确丢弃了它。两者共用 `agent/inbox/spliced` 日志格式。本实验验证写日志和冷恢复读取日志时对这一区别的解释一致。

## 验证的性质

设一次 splice 实际删除了至少一条消息。在写入端计算的 `outcome` 被恢复端读回时，恢复端进入“将被删消息登记为已领取”的分支，当且仅当写入端未要求丢弃且本条 splice 的插入列表为空。特别地，主动丢弃的消息不会因为**这条日志**被登记为已领取。

- 写入端取自 [ReactLoopInbox.mutate](../../upstream/packages/core/agent-loop/src/inbox.ts)。`claim` 传入 `discardRemoved = false`，显式 `splice` 传入 `true`。写入端计算可选的 `outcome` 字段，有值时把它写入日志。
- 读取端取自 [interruptedInboxRestores](../../upstream/packages/core/session/src/repair.ts) 的 `agent/inbox/spliced` 分支。它使用日志中的 `outcome` 和 `inserted` 决定是否将移除的消息加入 `claimed`。
- [extract.cjs](extract.cjs) 用 TypeScript AST 在原文件中定位写入端的初始化表达式和包围 `claimed.set` 的条件，原样复制表达式文本。两个顶层函数的名字和参数签名是实验添加的。传给生成函数的是消息 ID 数组。读取端只观察数组长度；组合定理对任意消息类型、任意消息数组和任意提取 ID 的函数成立，利用映射保留数组长度。`number` 在本例中翻译为 Lean 的 `Int`；实际删除数来自队列长度限制后的整数。
- [inbox.ts](inbox.ts) 是提取器给 LemmaScript 的输入，[inbox.ir.json](inbox.ir.json) 是 `lsc extract` 的 Raw IR。[inbox.types.lean](inbox.types.lean) 和 [inbox.def.lean](inbox.def.lean) 由同一输入生成。[inbox.proof.lean](inbox.proof.lean) 是这个实验另写的规格与证明。检查脚本从子模块重新提取并逐一比较这四份产物，再编译生成的 Lean 文件和证明。

定理的前提包含写出的字段在读回时保持原值，缺省字段读取为 `undefined`。定理覆盖所选判断及其组合。队列重放、按 ID 跟踪、后续 `user/message`、Map 迭代顺序、持久化和并发调度仍属于更大范围的证明。TypeScript 到 Lean 的翻译器属于信任基础。

## 实测结果

从固定的 dsh 子模块重新生成的四份产物与提交版本逐一相同。Lean 4.34.0 编译通过 `registers_iff` 和 `journal_then_recovery`。前者只依赖公理 `propext`，后者依赖 `propext` 和 `Quot.sound`。

负向对照在临时副本中将写入端的 `discardRemoved &&` 改为 `!discardRemoved &&` 并重新生成。生成的 Lean 模块仍可编译，原证明在 `registers_iff` 失败。具体反例是主动删除一条消息、插入列表为空：翻转后的写入端省略取消标记，读取端将其判为领取。

## 整个恢复函数直接使用原生 LemmaScript 的结果

在 `interruptedInboxRestores` 入口加上 LemmaScript 的 `//@ verify` 注释，对该文件运行 `lsc gen --backend=lean`，0.6.16 报告的首个错误为：

```text
Unsupported statement at line 46: type Splice = SessionEventMap['agent/inbox/spliced']
```

在临时副本里仅把这个类型别名移到函数外，再次生成时编译器报告 `Unsupported expression: ...inserted`。这段实参展开用于 `pending[target].splice(start, removedCount, ...inserted)`。两次尝试都在生成完整函数之前退出。

另试过用泛型数组参数直接包装读取条件。0.6.16 能生成纯函数，但其生成的 Velvet 方法编译时报 `Unknown identifier T`。当前案例使用具体的 ID 数组，并在组合定理中证明该投影保留本性质。

## 整个函数的适配实验

同一个检查脚本还会从子模块的 `interruptedInboxRestores` 和 `queuedMoveSource` 重新生成 [RecoveryProgram.ts](full/RecoveryProgram.ts)，交给 LemmaScript 生成 Lean，检查[整个恢复过程的定理](full/RecoveryProofs.lean)，然后逐条与 Node 中执行的原 TypeScript 对照。

[适配器](full/lower.cjs) 识别这两个固定函数中用到的 TypeScript 语句，将 switch 标签、贯穿的 case、每个分支的操作顺序、输出队列顺序和移动校验条件提取出来。未识别的操作会报错。生成的 [Lean 定义](full/RecoveryProgram.types.lean) 在[执行器](full/Recovery.lean)中运行。执行器手工实现数组 splice、按插入顺序迭代的 Map、日志折叠和结果组装。Map 更新已有 ID 时保留位置，删除后重新加入时排到末尾。这个前端专用于当前函数；操作模板到 Lean 语义的保真性仍依赖审阅和运行对照。

| Lean 定理 | 保证 |
|---|---|
| `batch_restored_in_order` | 从空状态将任意数量、ID 各异的消息插入同一队列，随后整批领取。若日志停在这里，返回同一队列的恢复记录，消息内容和顺序逐项相等；空批次没有恢复记录。 |
| `admitted_absent` | 对任意历史，末尾再写一条某 ID 的 `user/message`，每个成功返回的恢复队列都不含该 ID。 |
| `step_end_clears` | 任意可成功重放的历史，末尾写入 `step/end` 后恢复列表为空。 |
| `two_claimed_one_admitted` | 两条不同 ID 的消息一起领取，第一条写入历史，恢复列表恰好包含第二条的原消息。 |

[对照驱动](full/fixtures.cjs) 从生产文件读取并执行这两个完整函数，使用 Node 自身的 Array 和 Map。比较内容包含两个队列的输出顺序、每条 splice 的起始位置、完整消息负载，以及移动校验是否失败。用例包括 13 条针对顺序、更新、删除后重插和越界的历史，以及从空状态和已有待恢复消息的状态各枚举十种操作、最多三步。共 2,235 条，其中 1,698 条返回列表，537 条拒绝无效移动。

负向对照只在临时副本中对调两个输出队列的顺序。重新提取时，生成的 `targetOrder` 同步翻转；让改过的 TypeScript 与原 Lean 模型对照时，第一条双队列历史就报告返回顺序不同。

输入是已解码的日志字段、两个合法队列、整数索引与计数，事件携带的消息按字符串 ID 和不透明 JSON 负载表示。空缺删除数量取零，空缺 outcome 取 none。比较异常时观察拒绝这一结果，异常文本和堆栈不在性质内。Host 生成日志的并发时序、磁盘是否持久化了该前缀，均在此函数之外。

## 复现

实验使用 dsh `f8448f2581ced8b5ca48bb1ac9782e8ad7587057`、LemmaScript `a3eee9168434d7dec79447e00fcb70d2682d4c0a`（0.6.16）、Velvet `22ed7829f4a90e786eed9b193d29fe46e61fe949`、Lean 4.34.0。Lean 版本由 LemmaScript 的 `lean-toolchain` 决定。下面在已有 Git、Node/npm、elan/lake 的环境里从本仓库根目录执行。

```sh
git submodule update --init -- upstream
deps=$(mktemp -d)
git clone https://github.com/midspiral/LemmaScript.git "$deps/LemmaScript"
git -C "$deps/LemmaScript" checkout --detach a3eee9168434d7dec79447e00fcb70d2682d4c0a
git clone --branch lemma2 https://github.com/namin/velvet.git "$deps/velvet"
git -C "$deps/velvet" checkout --detach 22ed7829f4a90e786eed9b193d29fe46e61fe949
(cd "$deps/LemmaScript" && npm ci --ignore-scripts && npm run build)
(cd "$deps/LemmaScript" && lake exe cache get Mathlib.Tactic.SplitIfs Mathlib.Tactic.NormNum Mathlib.Algebra.BigOperators.Intervals Mathlib.Algebra.Ring.Int.Defs)
LSC_ROOT="$deps/LemmaScript" ./experiments/lemmascript-inbox/check.sh
```

## 旧定理能接到哪一层

`spec/properties.json` 登记 83 条性质。`theorems` 字段有 165 个不同的声明名，`counterexamples` 字段有 11 个，两者有 1 个重合。这个口径只统计[性质清单](../../docs/PROPERTIES.md)引用的结果。前面两个实验的六条定理都是新增的。

[PromptBridge.lean](full/PromptBridge.lean) 复用 `model.prompt-delivery` 的两个原定理。它直接导入 [Model.repaired_preserves_prompt](../../lean/model/Model/Proofs/Recovery.lean) 和 [Model.Liveness.accepted_prompt_delivered](../../lean/model/Model/Proofs/Liveness.lean)。桥接证明把旧模型中的「排队、已领取、已入历史」分别对应到扫描器中的普通队列、待恢复表、驱动记录的入历史标志。每条协议操作执行后，两边仍然对应，所以归纳可覆盖任意长度的该协议操作序列。重启时先计算实际的模型输出 `finish`，再把返回的恢复记录送回同一执行器。恢复错了就无法证明这一步对应。

这条证明追踪同一请求、同一消息、普通队列，覆盖提交、领取、写入历史和重启。重复提交按驱动中的收据位去重，允许的输入是已提交事件。驱动提供下一次领取及写入事件后，第二个定理才保证交付。控制器构建收据索引、Host 何时运行下一轮、写入是否已经落盘仍是边界。仓库主工程固定 Lean 4.36.0，LemmaScript 固定 4.34.0。实验把用到的旧模块源码原样放进临时目录，用 4.34.0 重新编译，随后和生成代码在同一次 Lean 检查中使用。

反向对照在临时副本中让重启跳过恢复记录。Lean 在 `one_event` 的 `claimed.restart` 分支报错：队列应含原消息，扫描器的队列实际为空。正常版本的两条桥接定理均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

[全目录实验](../lemmascript-catalog/README.md)继续核对了其余单元。每条旧定理、对应的源码投影、额外适配和缺口列在[逐项结果](../lemmascript-catalog/COVERAGE.md)中。设置同一份 `LSC_ROOT` 后，用 `./experiments/lemmascript-inbox/check.sh --catalog` 运行整套检查。
