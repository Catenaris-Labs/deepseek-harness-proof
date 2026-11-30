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

## 整个恢复函数的提取结果

在 `interruptedInboxRestores` 入口加上 LemmaScript 的 `//@ verify` 注释，对该文件运行 `lsc gen --backend=lean`，0.6.16 报告的首个错误为：

```text
Unsupported statement at line 46: type Splice = SessionEventMap['agent/inbox/spliced']
```

在临时副本里仅把这个类型别名移到函数外，再次生成时编译器报告 `Unsupported expression: ...inserted`。这段实参展开用于 `pending[target].splice(start, removedCount, ...inserted)`。两次尝试都在生成完整函数之前退出。

另试过用泛型数组参数直接包装读取条件。0.6.16 能生成纯函数，但其生成的 Velvet 方法编译时报 `Unknown identifier T`。当前案例使用具体的 ID 数组，并在组合定理中证明该投影保留本性质。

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
