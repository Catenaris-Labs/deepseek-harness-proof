# 单元 2：工具可见性（`index.ts` 的 `register`、`restrict`、`view`、`resolve`）

被测单元：`ToolsService` 的注册表。一个用例是一串操作，从全新状态逐步回放，每一步之后读出三个视角下看到的工具。上游提交 `2e39e70`。

## 出处

- **[SUB]** `docs/subsystems/tools.md`：第 165 行（`ToolRestriction`）、第 182 行（条件激活）、第 216 行（`ResolvedToolSet.view`）
- **[JSDOC]** `packages/core/tools/src/index.ts` 里 `register`、`restrict`、`view`、`get`、`executable`、`resolve` 的 JSDoc（同样出现在 [SUB] 生成的 Cordis API 一节）
- **[README]** `packages/core/tools/README.md` 第 71、88 行
- **[GLOSS]** `docs/glossary.md` 第 13、18、19 行

## 作用域

三个视角：`G`（全局视角，不带作用域）、`A`、`B`。`B` 的父作用域是 `A`。生产里的对应关系是：`A` 是预设（`agent-preset-registry` 用 `bindScopeParent` 把 agent 挂到预设的作用域下），`B` 是 agent。

## 规则

**V1　注册。** 可以注册到全局，也可以注册到调用者的作用域。同一层里重名的注册失败。[JSDOC register]

**V2　遮蔽。** 越近的注册越优先：作用域自己的注册遮蔽祖先的和全局的。[JSDOC view：“Nearer registrations shadow farther ones”；GLOSS 18]

**V3　继承。** 一个作用域继承的工具，是全局层加上作用域链上每个祖先作用域的注册。[SUB 165：“the deployment-global layer plus every ancestor scope on its chain”]

  - 冲突：[GLOSS 13] 说“Two levels, flat: scoped registrations do not inherit down”，[GLOSS 19] 说限制只过滤“the GLOBAL tool set”。生产代码用到了作用域链（预设 → agent），所以规格采用 [SUB]，glossary 的读法作为变体 `flat` 单独对照。记为问题 Q4。

**V4　限制的合法性。** 以下情况 `restrict` 失败 [JSDOC restrict：“Empty filters, unknown names, scope-local names, and reserved transport names fail”]：

  - 在全局上下文里调用（`global`）；
  - `allow` 和 `deny` 都没给（`empty`）；
  - 点到了当前不在继承集合里的名字，包括只在本作用域注册过的名字（`unknown`）。继承集合按 V3 确定。

  几个错误同时成立时，文档没有规定报哪一个。规格取 `global`、`empty`、`unknown` 这个顺序，这是我做的选择，不是文档的规定。

**V5　限制的效果。** [SUB 165]

  - 限制作用在继承来的工具上；多条限制取交集。
  - 作用域自己的注册不受限制影响：“stay exempt so a delegated child keeps the tools it answers through”。
  - 限制是活的：只有 `deny` 的过滤器会放过之后才注册、名单上没有的继承工具，而 `allow` 名单会把它们排除。
  - 对 `B` 生效的限制包括 `B` 自己的和祖先 `A` 的。[JSDOC view：“Restrictions across the scope chain intersect over inherited global and ancestor tools”]
  - 歧义：[SUB 165] 也说限制“applies to the tools a scope inherits”。按这句话，`A` 的限制只管 `A` 继承的工具（全局的），不该过滤 `A` 自己注册、再被 `B` 继承的工具。规格按 JSDoc 的字面意思写（变体 `chain`，默认），另一种读法作为变体 `own-exempt` 对照。记为问题 Q5。

**V6　撤销。** `register` 和 `restrict` 返回的撤销函数，恰好撤掉那一次注册或限制。[JSDOC：“the exact disposer that unregisters the tool / lifts this restriction”]

**V7　全局视角**只看到全局注册，不受任何限制影响。（限制只能放在作用域里，见 V4。）

**V8　查找和执行一致。** `get(name, s)`、`executable(name, s)`、`definitions(s)` 给出同一组定义：被限制掉的工具不出现在提示词里，也拒绝执行，“indistinguishably from a nonexistent one”。[GLOSS 19；JSDOC get、executable；所有注册都不带 `when`]

**V9　步骤快照。** `resolve` 对 agent `s` 做一次快照，记下当时可见的注册。之后 `view(s)` 只返回快照里、并且现在仍然是同一个注册、仍然可见的工具；`view` 对别的作用域返回空。撤销、同名替换、新的限制，都会让快照里的工具失效；被撤销后重新注册的工具不会回到快照里。[SUB 182、216；README 71；JSDOC resolve：“Removed registrations cannot be restored”]

## 输入

`steps`：一串操作，每个操作是下面之一：

- `reg {scope: G|A|B, name: x|y}`：注册一个工具。这个注册的标签是“作用域 + 步骤号”，例如 `A0`。
- `restrict {scope: G|A|B, allow, deny}`：`allow` 取 null、`[]`、`[x]`、`[y]`；`deny` 取 null、`[x]`、`[y]`。
- `undo {step: k}`：调用第 k 步拿到的撤销函数。
- `snap`：对 `B` 调用 `resolve`，替换之前的快照。

**前置条件**：`undo` 只能指向更早的、成功了的 `reg` 或 `restrict`，并且那一步还没被撤销过。文档没有规定撤销两次会怎样。

## 输出

每一步一个输出：

- `error`：上面的错误代码之一，成功时为 null。
- `G`、`A`、`B`：各视角下 `get` 和 `executable` 对 `x`、`y` 的结果（注册的标签，或 null），以及 `definitions` 的标签（排序后）。
- `snapB`、`snapA`：快照的 `view(B)` 和 `view(A)`；没有快照时为 null。

## 问题

- **Q4**　[GLOSS 13] 说作用域只有两层、扁平，作用域注册不会向下继承；[SUB 165] 和代码却让 agent 继承预设作用域的注册和限制。glossary 是不是过时了？
- **Q5**　祖先 `A` 的 `allow` 限制，要不要过滤 `A` 自己注册、再被 `B` 继承的工具？按代码，会过滤：`A` 自己看得到这个工具，它下面的 agent `B` 却看不到。
