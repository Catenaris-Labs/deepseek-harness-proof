# 单元 2 报告：工具可见性

被测对象：`deepseek-ai/deepseek-harness` 提交 `2e39e70`，`ToolsService` 的 `register`、`restrict`、`get`、`executable`、`definitions`、`resolve`。作用域用真实的 `createScope` 创建，父子链和生产里“预设 → agent”的结构一样。

## 结论先说

**按 `docs/subsystems/tools.md` 写的规格，和代码在全部用例上一致，没有发现 bug。** 发现的是两处文档之间的分歧，需要团队确认哪个是设计意图：

- **Q4　glossary 过时了。** `docs/glossary.md` 第 13 行说作用域“Two levels, flat: scoped registrations do not inherit down to subagents”，第 19 行说限制只过滤“the GLOBAL tool set”。代码却让 agent 继承预设作用域里注册的工具，也受预设作用域的限制约束（`tools.md` 第 165 行就是这么写的）。按 glossary 写的变体 `flat`，和代码在 12,320 个用例上不一致。最小例子：在预设作用域注册 `x`，按 glossary 它下面的 agent 看不到，实际看得到。
- **Q5　祖先的 `allow` 名单会挡掉祖先自己的工具。** 预设作用域 `A` 注册工具 `x`，再加一条 `restrict({allow: []})`。结果是 `A` 自己看得到 `x`，挂在 `A` 下面的 agent `B` 却看不到。这符合 `view` 的 JSDoc（“Restrictions across the scope chain intersect over inherited global and ancestor tools”），但和 `tools.md` 第 165 行的另一句“`ToolRestriction` applies to the tools a scope inherits”有出入：`A` 并没有继承 `x`。按后一种读法写的变体 `own-exempt`，和代码在 542 个用例上不一致。**目前在生产中不会触发**：上游所有 `restrict` 调用（subagent 的 `toolFilter`、timeline、browser-use）都放在 agent 作用域上，预设作用域本身不调用 `restrict`。

## 文件

| 文件 | 内容 |
|---|---|
| [RULES.md](../../../spec/gate/unit2-visibility.md) | 规则 V1–V9（逐条注明出处），问题 Q4、Q5 |
| [domain.json](../../../evidence/gate/unit2-visibility/domain.json) | 操作序列，最多 3 步，穷举 |
| [domain.random.json](../../../evidence/gate/unit2-visibility/domain.random.json) | 同样的操作，长度不限，随机生成 |
| [probe.ts](../../../evidence/gate/unit2-visibility/probe.ts) | 真实的 `ToolsService` 和 `createScope`；每步之后读三个视角和快照 |
| [../../../lean/properties/gate/unit2-visibility/Unit2.lean](../../../lean/properties/gate/unit2-visibility/Unit2/Proofs.lean) | 模型（三个变体）、前置条件和七条定理 |
| [bugs/](../../../evidence/gate/unit2-visibility/bugs) | 8 个贴近现实的 bug 补丁 |
| [trace.json](../../../evidence/gate/unit2-visibility/trace.json) | 规则对应的文档行和代码行，已 pin |

复现：

```bash
cd lean/properties/gate/unit2-visibility && PATH="$HOME/.elan/bin:$PATH" lake build && cd ..
../../../semantic-modeling-harness/bin/smh check smh.json --report report.chain.json
../../../semantic-modeling-harness/bin/smh check smh.json --domain domain.random.json --sample 5000 --seed 1 --report report.random.json
../../../semantic-modeling-harness/bin/smh check smh.json --semantics "../../../lean/properties/gate/unit2-visibility/.lake/build/bin/unit2-semantics own-exempt" --report report.own-exempt.json
../../../semantic-modeling-harness/bin/smh check smh.json --semantics "../../../lean/properties/gate/unit2-visibility/.lake/build/bin/unit2-semantics flat" --report report.flat.json
```

## 检查了什么

一个用例是一串操作，每次从全新状态回放。每一步可以是下面之一：

- 在 `G`（全局）、`A`（预设）、`B`（agent）里注册 `x` 或 `y`；
- 在某个作用域里加一条限制，`allow` 和 `deny` 各取几种值；
- 撤销之前某一步；
- 把之前某一步建的同一个定义对象再注册一次，模拟插件热重载；
- 对 `B` 做步骤快照（`resolve`）；
- 关闭快照。

每一步之后比较三个视角下 `get`、`executable`、`definitions` 的结果、错误代码，以及快照的 `view(B)` 和 `view(A)`。没有任何桩：注册表、作用域、快照都是真实代码。

| 检查 | 用例 | 结果 |
|---|---|---|
| 穷举，最多 3 步 | 112,945 个输入，前置条件保留 89,063 个 | 全部一致 |
| 随机，长度不限（平均约 11 步，最长 30 步） | 5,000 个（种子 1） | 全部一致 |
| 变体 `own-exempt`（Q5 的另一种读法） | 穷举 | 542 个不一致 |
| 变体 `flat`（glossary 的读法） | 穷举 | 12,320 个不一致 |

前置条件只排除一种文档没有定义的输入：撤销一个没有成功、或者已经撤销过的步骤。

随机用例覆盖到了所有关心的结构。下面是同一个种子的 5,000 个随机输入，按步、按名字统计的次数（未经前置条件过滤）：

- `B` 看到 `A` 的工具：12,400 次；
- 出现 Q5 的情形（`A` 看得到自己的工具，`B` 看不到）：3,314 次；
- 全局工具在 `B` 里被限制掉：4,233 次；
- `B` 看得到、快照里却没有（被撤销、替换、新限制挡掉，或快照已关闭）：17,537 次；
- 四种错误代码都出现过：`duplicate` 2,341 次，`unknown` 4,823 次，`global` 3,166 次，`empty` 128 次。

## 定理

全部已证明，没有 `sorry`：

- `replay_length`：每一步恰好一个输出。
- `global_view`：全局视角只看全局注册，不受限制影响（V7）。
- `own_wins`：作用域自己的注册总是它看到的那个，不受任何限制影响（V5 的豁免）。
- `restrict_narrows`：加一条限制，不会让原来看不到的工具变得可见，也不会换成另一个注册。
- `restrict_order`：限制的先后顺序不影响结果。
- `snap_sound`：快照不会给出 `B` 现在看不到的注册（V9）。
- `snap_admitted`：快照不会给出拍快照时没有准入的名字（V9）。

## 检查能不能发现错误

**故意写错的模型**：两个变体分别有 542 和 12,320 个不一致，说明检查能区分这几种读法。

**手写的 bug 补丁**（smh `67df033`，穷举 89,063 个用例）：8 个里杀死 7 个。

| 补丁 | 结果 |
|---|---|
| 多条限制取并集，而不是交集 | 杀死 |
| 作用域自己的注册也受限制 | 杀死 |
| 有 `allow` 时忽略 `deny` | 杀死 |
| 限制可以点到本作用域自己注册的名字 | 杀死 |
| 快照只比名字，不比注册是不是同一个 | 杀死 |
| 只看本作用域的限制，不看祖先的 | 杀死 |
| 有 `allow` 时不检查名字是否已知 | 杀死 |
| 祖先之间的遮蔽顺序反了 | **存活** |

有用例运行到存活补丁修改的那一行。这个变异要在作用域链上有两层以上的祖先时才会显出差异。这里的链只有一层祖先（预设），和生产一样：预设作用域由 `createScope(this.owner, key)` 创建，自己没有父作用域。

**生成的变异体**：范围是 `index.ts` 的 78–86 行和 162–298 行。

- 第一轮杀死 34/43。存活的变异体暴露了两个输入空间的缺口：没有“同一个定义对象撤销后再注册”，也没有“关闭快照”。这两条都是 V9 的承诺，补进输入空间后重跑，杀死 36/43。
- 用 smh `67df033` 按相同范围和种子 2 重跑，8,000 个抽样输入经前置条件归整后得到 7,356 个用例。生成器新增了 5 个删除 `throw` 的变异，检出其中 3 个。合计检出 39/48 个，9 个存活（6 个被用例运行到、3 个未运行到）。
- 第 216、290 行的两个存活变异，要“注册 → 快照 → 撤销 → 重新注册”四步才会显出差异，超出了穷举的 3 步。用种子 3 生成 3,000 条随机长序列复查，检出 12/14 个，其中包括这两个变异。
- 合并两组生成变异测试，仍有 7 个存活：
  - 177 行：拒绝对保留名 `run_code` 设置限制。输入域没有这个名字。
  - 212、221 行：往 `knownNames` 里加名字。它只用于提示词顺序校验，不影响可见性。
  - 266、278 行：`resolve` 里的取消检查。输入空间里没有取消。
  - 275、276 行：`when` 条件抛错后的取消检查与错误转换。输入空间里的注册都不带 `when`。

## 没有覆盖的

- `when` 条件激活（快照里的条件求值）、`resolve` 的取消。
- 作用域换父（`agent-preset-registry` 的 `rebind`：预设升级时，agent 被挂到新的预设版本下）。
- `run_code` 保留名，以及 `register` 的定义校验。
- `tools/change` 事件、`definitions` 的顺序（文档只承诺“顺序不变时前缀可复用”）。
- 两层以上的作用域链：见上面存活的补丁。
