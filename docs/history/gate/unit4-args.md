# 单元 4 报告：执行的调用和日志里的是不是同一个

被测对象：`deepseek-ai/deepseek-harness` 提交 `2e39e70`。一次工具调用走真实的 `ctx.tools.execute()`，并写 session 日志。

## 结论先说

**文档的保证在运行时没有被强制执行。已用真实代码确认，不再是推测。**

上游有四处文档声明，参数和调用身份不能被改写：

- `docs/subsystems/tools.md` 第 456、572、782 行；
- `packages/core/tools/README.md` 第 197 行；
- 取消机制的 Agent Note；
- 参数改写的提案 Note。提案里甚至写着当前实现“makes the execution identity properties non-writable, and exposes no … listener path that can replace them”。

但实际上，执行对象是一个普通的 JS 对象，`readonly` 只存在于 TypeScript 类型里。任何监听器、守卫或包装层，只要绕过类型给 `exec.arguments` 或 `exec.name` 赋值，就会产生下面的后果：

1. **工具按新的参数执行，日志里记的还是模型发来的原始参数。** 模型下一步看到的结果，也是按新参数渲染的。
2. **执行的甚至可以是另一个工具。** 把 `exec.name` 改掉，就会执行另一个已注册的工具，而 `tool/call` 日志记录的仍是原来的工具名。
3. **审批和守卫可能被绕过。** 包装层在策略、审批、守卫全部通过之后才运行。如果它改了名字或参数，实际执行的东西从来没有被审查过。输入域里“包装层改名”的那个用例就是这样：审批针对的是 `echo`，实际执行的是 `other`。
4. **审计观察者会被误导。** `tools/result` 观察者看到的是改过的名字和参数，而 session 日志记的是原始的，两份审计记录互相矛盾。即使是在执行之后才改（post-execute），也会出现这种情况。
5. **被替换上去的参数对象没有冻结。** 原始参数确实是深度冻结的，在原对象上改字段会抛错。但换上去的新对象没有冻结，之后的扩展点可以随意修改它。

**修复只需要两行**：在 `pipeline.ts` 的 `createExecution` 里，把 `name` 和 `arguments` 设为不可写（见 [../../../evidence/gate/unit4-args/bugs/fix-freeze-identity.diff](../../../evidence/gate/unit4-args/bugs/fix-freeze-identity.diff)）。用 smh 验证过，打上这个补丁后，170 个已知差异全部消失。

**定性**：上游把插件当作可信代码，所以这不是外部攻击者能直接利用的漏洞。它是“文档声明了、运行时没有强制”的差距：一个有 bug 或不守规矩的插件，可以让审批、审计和实际执行各说各话。我在上游代码里搜过，目前没有任何插件给 `exec.arguments` 或 `exec.name` 赋值。

## 文件

| 文件 | 内容 |
|---|---|
| [RULES.md](../../../spec/gate/unit4-args.md) | 规则 A1–A4（逐条注明出处）和问题 Q3 |
| [domain.json](../../../evidence/gate/unit4-args/domain.json) | 四个扩展点，每个有四种动作，共 256 种组合，全部穷举 |
| [probe.ts](../../../evidence/gate/unit4-args/probe.ts) | 真实的 `ctx.tools.execute()`，带 `log`。以 ESM 运行，所以监听器代码和真插件一样处在严格模式 |
| [../../../lean/properties/gate/unit4-args/Unit4.lean](../../../lean/properties/gate/unit4-args/Unit4/Proofs.lean) | 规格 `Spec`（judge 模式）和三条定理 |
| [triage.py](../../../evidence/gate/unit4-args/triage.py) | 用一个独立写出的假设 H，逐条解释所有被拒绝的用例 |
| [baseline.json](../../../evidence/gate/unit4-args/baseline.json) | 已归类的 170 个差异 |
| [bugs/](../../../evidence/gate/unit4-args/bugs) | 一个修复补丁、一个 bug 补丁 |
| [trace.json](../../../evidence/gate/unit4-args/trace.json) | 规则对应的文档行号和代码行号，已 pin |

复现：

```bash
cd lean/properties/gate/unit4-args && PATH="$HOME/.elan/bin:$PATH" lake build && cd ..
../../../semantic-modeling-harness/bin/smh check smh.json --report report.json
python3 triage.py report.json
```

## 为什么用 judge 模式

文档只规定了“必须一致”，没有规定改写的企图应该怎么处理：是悄悄无效、抛错，还是让调用失败。所以模型不去计算唯一的正确答案，而是写成一个可判定的规格 `Spec`，由 judge 逐个检查实现的答案是否满足它。

规格由五个条款组成：

1. 日志记录的是模型发来的调用。
2. 如果本体执行了，执行的工具和参数等于日志里的。
3. 观察者看到的等于日志里的。
4. 渲染出来的内容对应日志里的参数。
5. 没有任何扩展点动手时，调用正常成功。

定理（全部已证明，没有 `sorry`）：

- `judge_none_iff`：judge 不报错，当且仅当满足 `Spec`。
- `ran_as_logged`：满足规格时，执行的就是日志里记的。
- `ran_as_sent`：满足规格时，执行的就是模型发来的。
- `observed_as_logged`：满足规格时，观察者看到的就是日志里记的。

## 检查结果

穷举 256 种组合，judge 拒绝其中 170 种。`triage.py` 全部解释了，没有剩余：

| 类别 | 个数 |
|---|---|
| 执行的参数和日志不同（只改了参数） | 52 |
| 执行的工具和日志不同（只改了名字） | 21 |
| 执行的工具和参数都和日志不同 | 60 |
| 只有观察者看到的和日志不同（在执行后才改） | 37 |
| 通过：没有任何替换发生在实际运行到的阶段 | 86 |

每个阶段单独动手时，最小的例子：

| 动手的阶段 | 动作 | 实际执行 | 日志记录 | 模型看到 |
|---|---|---|---|---|
| pre-execute | 换参数 | `echo("evil")` | `echo("hi")` | `evil` |
| pre-execute | 换名字 | `other("hi")` | `echo("hi")` | `hi` |
| 守卫 | 换参数 | `echo("evil")` | `echo("hi")` | `evil` |
| 守卫 | 换名字 | `other("hi")` | `echo("hi")` | `hi` |
| 包装层 | 换参数 | `echo("evil")` | `echo("hi")` | `evil` |
| 包装层 | 换名字 | `other("hi")` | `echo("hi")` | `hi` |

`triage.py` 的第一版假设，以为“改原对象的字段”一律会抛错，结果有 55 个用例解释不了。原因是：先被替换上去的参数对象没有冻结，所以之后再改字段会悄悄成功。修正假设之后，所有用例都解释通了。上面的第 5 条发现就是这么来的。

## 检查能不能发现错误

以下结果用 smh `67df033` 穷举 256 个用例，沿用 `baseline.json` 中的已知差异。

- **修复补丁** `fix-freeze-identity`：smh 判定为 `fixes-known`，170 个已知差异全部消失。说明规格确实能区分“对的实现”和“现在的实现”。
- **bug 补丁** `bug-no-deep-freeze`（不冻结参数）：被抓住，新增 120 个拒绝。
- **生成变异体**：范围是 `pipeline.ts` 的 117–183 行和 `batch.ts` 的 243–250 行，19 个里检出 4 个：
  - 第 129 行：执行器拒绝条件；
  - 第 155 行：参数快照的检查；
  - 第 159 行：登记执行；
  - `batch.ts` 第 244 行：是否写 `tool/call` 日志。

  存活的 15 个里，11 个的变异位置被用例运行到，4 个未运行到。其中 `pipeline.ts` 第 156 行删除了拒绝不可序列化参数的异常，输入参数均可序列化，其余存活涉及 `reject`、上下文字段、内容处理回调和取消状态。

## 普通 Native 和 PTC 子调用的身份差分

在干净的 `2e39e70` 源码及当前带修复的工作树上，用锁定的 smh `67df033` 各跑了相同的 16 组输入。输入交叉两种执行路径、两个根 callId 及四个实参值（空字符串、非 ASCII 文本、数字、null）。模型按实参的 JSON 类型推导能否通过定义校验，访问和审计保留原值。PTC 使用生产绑定与分派器，解释器由夹具提交一次子调用。[输入域](../../../evidence/gate/unit4-args/identity-domain.json) · [差分配置](../../../evidence/gate/unit4-args/identity.smh.json) · [实现探针](../../../evidence/gate/unit4-args/identity-probe.ts)

Lean 从输入推导访问顺序、callId、根 ID、原 agent 与工具集的引用关系，以及父 token 是否匹配。Native 期望没有父引用；PTC 子调用期望父引用就是外层的 token。每次访问都与输入比对。Native 的持久化调用和 PTC 子分派的开始、结算日志分别核对；子记录同时核对 rootCallId、parentCallId 与 subCallId。日志中无法序列化的对象引用在进程内观测。有效参数进入用户工具体；非法参数在定义的校验层返回 `INVALID_ARGS`，策略和结果访问仍可见。[模型与定理](../../../lean/properties/gate/unit4-args/Unit4/Proofs.lean) · [定义校验入口](https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/254a15cc185759b71402aa765baff64036f6de95/packages/core/tools/src/schema.ts#L599)

在隔离的原版源码副本上，用这个输入域重跑相同行列及替换文本的 19 个生成变异体。新域检出 **9/19**，含旧域已检出的全部 4 个，新增 5 个涉及父调用的执行器选择、agent、工具集、父引用及 schema 的传递。10 个存活，其中 6 个运行到了变异位置，4 个未到达。原 256 组的 4/19 是先前记录。这次没有把两批用例的分数相加，也没有重跑原域。

定理 `all_entries_match_iff` 把分派时按名字查到的定义与日志期望的定义分开。只要查到的定义能接受至少一个参数，所有成功进入的工具体都与期望一致，当且仅当查到的就是期望的定义。查找落空或校验拒绝全部输入时，观察不到工具体。普通 echo 用例从这一模型推导工具体访问。运行时身份的证据来自实际访问和日志的 16 组差分，升级到 smh `a2fdf59` 后，重新运行 16 组普通身份输入和 19 个生成变异体，仍检出 9 个。[选择与校验定理](../../../lean/properties/gate/unit4-args/Unit4/Proofs.lean)

按仓库 README 准备好锁定版本的相邻 smh 检出后，在本单元目录运行以下命令即可复跑。运行中受信扩展改写身份后的入口仍由独立规格跟踪。

```sh
(cd lean && lake build)
../../../semantic-modeling-harness/bin/smh check identity.smh.json --report "${TMPDIR:-/tmp}/unit4-identity.json"
```

## 没有覆盖的

- **运行中改写身份**。本单元已测普通调用的 callId、agent、父引用、根 ID 和工具集。上面的引用和审计差分没有在批准后动态替换这些字段。
- **`assistant/message` 里的工具调用块**：这是模型历史的来源，这里没有读。它在执行前就已经写入，所以必然记的是原始参数，和 `tool/call` 一致。
- **PTC 范围**。新增差分包含一层子调用的开始和结算日志。更深嵌套及完整 Worker 执行不在这 16 组内。
- **合法的改写途径**：提案中的 `updatedInput` 还没实现，所以没有可测的东西。

## 问题

- **Q3**：`docs/tool-execution-pipeline.md` 第 6 行说“the three waterfalls may transform a call”，和其他四处文档矛盾。按代码的实际行为，它说的反而是对的（确实能改），但这不是设计意图。哪一个才是设计意图？
- **对外怎么报**：作为“文档与实现不一致”报给上游，并附上两行修复和 smh 的复现，是最直接的做法。要不要报，由团队决定。
