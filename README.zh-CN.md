# DeepSeek Harness 运行时的形式化验证

[English](README.md) | 中文

**网页：**[https://catenaris-labs.github.io/deepseek-harness-proof/](https://catenaris-labs.github.io/deepseek-harness-proof/)——中英双语，介绍证明了什么、修复了什么，以及每个修复怎样做了回归验证。

**技术报告** · 被测版本：[`deepseek-ai/deepseek-harness`](https://github.com/deepseek-ai/deepseek-harness) 提交 `2e39e70496aa02986ca6a820c5d497e816b69d7e`（2026-11-18）

第二版验证运行时授权与隔离。每个单元都用 Lean 陈述并证明性质，再用差分检查或集成测试比对真实实现。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1) 跟踪这项工作。

单元 9–52 的逐项结论、真实用例和有限域差分范围见[模型与实现证据](docs/LEAN-MODEL-COVERAGE.md)。

**当前进展。** 单元 1–8 检查工具调用关卡与隔离；单元 9–52 沿审批、队列、崩溃恢复、文件交付和 Web 界面端到端跟踪请求。52 个单元的复核与后续测试共确认 10 个实现问题。十项修复均已纳入 Host 基线，每项一个提交。[summary.md](summary.md) 分两部分说明 Lean 证明了什么、哪些规格在实现上不成立，并给出各自的证据和补丁状态。这些问题尚未报告给上游。下文第 1–3 节是第一版报告，除特别说明外只涉及单元 1–4；3.2 节同时列出这 10 个问题。

## 摘要

DeepSeek Harness 是一个 agent 运行框架：模型提出工具调用，框架决定这些调用能不能执行、怎样执行。决定权集中在一道“工具调用关卡”上：可见性限制、策略、用户审批、守卫。它是模型和真实副作用（读写文件、运行命令、访问网络）之间唯一的防线。

我们把这道关卡拆成四个单元，先把代码翻译成 Lean 语义模型，用差分测试工具 smh 在真实的 TypeScript 代码上核对模型与实现一致，并用注入 bug 的方式证明核对本身有效；再从官方文档写出规则，证明模型满足这些规则。

结论：**在插件守规矩的前提下，没有发现能让工具绕过关卡而被执行的路径。** 发现了一个文档声明与运行时不一致的问题：插件可以改写调用的参数和工具名，让执行、日志和审批对不上，两行代码即可修复。另外还有几处需要设计方确认的文档分歧。

---

## 1. DeepSeek Harness 是什么

DeepSeek Harness（`dsh`）是 DeepSeek AI 开源的 agent 运行框架，目前处于开发者预览阶段。它建立在 Cordis 插件框架之上，采用“一切皆插件”的架构：模型适配器、工具注册表、会话日志，乃至 agent 循环本身都是插件，都可以通过配置替换。框架没有一个特权内核，扩展的方式是在其他插件旁边挂载新插件。

一个 agent 的基本循环是：把会话历史和可用工具发给模型；模型返回一组工具调用；框架执行这些调用，把结果写回会话；然后进入下一轮。所有对模型可见的东西都必须能从会话日志重建。

### 1.1 工具调用关卡

一个工具调用从模型提出到真正执行，要经过下面几层：

1. **可见性。** 工具注册在全局，或注册在某个作用域里（预设、agent）。作用域可以用 `restrict` 限制自己继承的工具。被限制掉的工具既不出现在提示词里，也不能执行。AgentLoop 在每一步开始时对可见工具拍一个快照（`resolve`），这一步的所有调用都以快照为准。
2. **执行器。** 原生模式下，模型直接调用工具。代码模式（PTC）下，模型只能调用 `run_code`，在程序里通过绑定函数发起子调用。
3. **执行管线**，每个调用（包括 PTC 子调用）都要依次经过：
   - `tools/pre-execute` 策略：放行、拒绝、取消，或要求审批（ask）；
   - 用户审批：只有“允许一次”才继续；
   - 守卫：任何一个守卫拒绝，调用都失败，而且守卫只能拒绝、不能放行；
   - `tools/execute` 包装层，然后是工具本体；
   - `tools/post-execute`，以及结果通知 `tools/result`。
4. **日志。** 调用和结果写入会话日志（`tool/call`、`tool/result`；PTC 子调用另记 `tool/ptc-dispatch-start` 和 `tool/ptc-dispatch`）。

策略、守卫、包装层都由插件提供，所以关卡的安全性取决于两件事：管线本身是否按文档执行，以及插件能不能越权。

## 2. 我们做了什么

### 2.1 要回答的问题

文档对关卡做了许多保证，比如：

- “拒绝不可翻盘”；
- “守卫只能让限制更紧”；
- “子调用走完整的管线”；
- “参数不能被改写，因为历史、审计、界面和执行必须一致”。

我们要回答的是：**真实代码是否兑现了这些保证？**

### 2.2 方法

项目先手写 Lean 模型描述 TypeScript 的行为，后来才从文档整理出编号规格。现在每个单元的模型都照原版 `2e39e70` 写，连同 bug，修复版 `254a15c` 是它的 `fixed` 变体。下面三部分分别回答三个问题。

1. **规格要求什么？** 每条规则附上上游手册、README、JSDoc 或设计笔记的出处。歧义保留每种合理读法，有包含关系时标出较严格的读法。互不包含或文档没有规定的行为列为文档没说清的地方。trace 固定规则原文和对应代码片段。
2. **模型能否预测真实结果？** 给可执行 Lean 和生产 TypeScript 探针同一组输入，比较声明的观测字段。较大的系统使用真实事件重放、有限域内核证书和持久化日志前缀扫描。变异测试衡量模型对照能发现哪些故意引入的变化。生产模型均为手写，LemmaScript 和 Thales 均未能为真实 PTC 取消判定函数生成可执行译本。[试译记录](docs/SMH-TRANSLATION.md)
3. **实现是否满足规格？** 每条编号规则都是一条量化模型输入的 Lean 定理：原版做到的直接证明；没做到的在原版模型上证伪、在真实代码上复现反例，再在 `fixed` 变体上证明成立。独立的可执行规格谓词（judge）还会检查有限域里真实实现的输出。同一输入可以有多个合法结果。守卫单调性等涉及两次运行的性质仍由定理或成对测试承担。记录过的歧义在两版上直接核对被拒输入及实际输出。每项运行结论都以相应的实测域为限。[规则](spec/) · [变异结果](docs/SMH-MUTATIONS.md)

### 2.3 检查的范围

| 单元 | 检查对象 | 输入 | 用例 |
|---|---|---|---|
| 1 放行 | 单次调用经过策略、审批、守卫、取消、包装层 | 工具是否存在、策略的五种决定、审批的四种答复、0–3 个守卫、七种取消时刻等 | 21,000，穷举 |
| 2 可见性 | 注册、遮蔽、限制、撤销、步骤快照 | 全局 / 预设 / agent 三层上的操作序列 | 89,063 个有效序列，穷举；外加 5,000 个随机长序列 |
| 3 代码模式 | 直接调用、子调用、中途限制或替换、取消 | 直接调用的工具、程序调用的工具、策略、审批、守卫、中途事件 | 7,488，穷举 |
| 4 一致性 | 执行的、日志里的、观察者看到的是否同一个调用 | 四个扩展点各自对执行对象做的四种动作 | 256，穷举 |
| 附带 | 准备和执行之间注册表变化 | 是否带快照、改动方式、改动时机 | 32，穷举 |

真实运行的代码包括工具注册表、作用域、原生和 PTC 执行器、批处理调度、执行管线和审批服务。换成桩的只有外部输入：策略监听器、审批答复者、守卫和工具本体都按输入返回固定的结果；PTC 运行时是一个按输入依次调用绑定的脚本替身，和上游自己的测试用的是同一个做法。

## 3. 结论

### 3.1 主要结论

**在插件守规矩的前提下，关卡兑现了文档的保证。** 在全部用例中，没有一个工具在策略拒绝、审批未通过、守卫拒绝、被限制或已取消的情况下被执行。具体来说：

- 单元 1：拒绝和取消不可翻盘；守卫只会收紧，和注册顺序无关；ask 只在审批通过时放行；审批通过后仍要过守卫。
- 单元 2：作用域自己的注册不受限制影响；多条限制取交集，和顺序无关；步骤快照在撤销、替换、新增限制后立即失效，并且不会恢复被撤销的注册。
- 单元 3：PTC 模式下只有 `run_code` 能直接调用；每个子调用都走完整管线；被限制的工具在程序里没有绑定；程序运行中途的限制或同名替换立即生效。
- 附带检查：模型发起的调用带步骤快照，准备之后注册表的任何变化都会让调用失败，不会执行别的定义。

这些性质在 Lean 模型上被证明（单元 1–4 合计 35 条定理；单元 1–52 和附带检查现有 733 条手写模型定理和 377 条规则定理，共享模型另有 171 条）。在已检查的输入域内，作用域链和分派时查找模型与真实输出一致。单元 4 对两版分别使用对应的执行语义，独立的规格判据能区分修复前后的行为。2026 年 11 月 21 日的历史运行（smh `67df033`）检出 25 个注入错误中的 22 个。本轮用 smh `a1f8d71` 重跑相同的 25 个注入错误。只用模型检出 22 个，只用独立 judge 检出 21 个，两者并用检出 22 个。正向修复和 side 探针另列。[变异结果](docs/SMH-MUTATIONS.md)

### 3.2 发现的问题

系统测试确认了 10 个实现问题。十项都有补丁。每一处都是一条我们写下的、在真实实现上不成立的规格。被违反的性质、反例和证据见 [summary.md](summary.md)。

| # | 问题 | 单元 | 影响 |
|---|---|---|---|
| [1](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/1) | 同一批工具调用 ID 重复，会话日志读不回来 | 31 | 会话无法再打开 |
| [2](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/2) | Host 崩溃弄丢已取走、未写入历史的用户消息 | 21 | 用户输入消失，重发被去重 |
| [3](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/3) | 冷加载时「未启动」工具卡没有工具名和参数 | 34 | 仅界面 |
| [4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4) | 调用 ID 复用时两张工具卡合成一张 | 30、31 | 仅界面 |
| [5](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/5) | 插件能改写工具名和参数（即下文问题 1） | 4 | 审计与执行不一致 |
| [6](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/6) | 崩溃时待批的审批永远缺「决定」记录 | 23 | 仅审计 |
| [7](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/7) | 文件被替换后旧版本链接可能返回新内容 | 25 | 很小 |
| [8](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/8) | 插话时 JSONL 批次写入不完整，已受理消息丢失；默认 zstd 下也可触发 | 14 / 21 后续复核 | 修复版以单条持久记录移动消息 |
| [9](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/9) | 后台任务运行期间崩溃，登记永远没有结算记录 | 崩溃前缀扫描 / 单元 38 | 修复版在可写恢复时补记一次中断结算 |
| [10](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/10) | 普通 Web 停止落在消息被领取、尚未写入 `user/message` 之间，已受理消息丢失 | await 点交错测试 | 原版丢失输入；修复版在全部 25 种窗口内停止调度中保住了输入 |

第 10 项处理普通 Web 停止。第 2 项要求承诺丢弃已落盘的调用方等待回执。回执失败由 agent 循环自己记警告；停止、销毁、归档和 ACP 通知不等待回执，直接继续收尾。第 5 项封闭执行对象，结算前只允许临时替换信号。两组证书在每个基线上分别覆盖 256 组插件动作和 192 组字段写入时序。[适用范围](findings/10-cancel-drops-claimed-prompt/README.md)

本节以下是第一版对单元 1–4 的分析。

**问题 1：参数和工具名可被改写（已确认，建议修复）。** 文档在四处声明执行参数和调用身份不可改写。但执行对象是普通的 JS 对象，`readonly` 只存在于 TypeScript 类型里。一个插件只要绕过类型给 `exec.arguments` 或 `exec.name` 赋值：

- 实际执行的参数，甚至实际执行的工具，都和会话日志里记录的不同；
- 包装层在审批和守卫之后运行，它改写的调用从来没被审查过；
- 结果观察者和会话日志，两份审计记录互相矛盾。

256 种组合里有 170 种出现这种不一致。在创建执行对象时把这两个字段设为不可写，两行的早期验证补丁消除了全部差异（[evidence/gate/unit4-args/bugs/fix-freeze-identity.diff](evidence/gate/unit4-args/bugs/fix-freeze-identity.diff)）。上游把插件视为可信代码，目前也没有插件这样做，所以这不是外部可利用的漏洞，而是“文档声明了、运行时没有强制”的差距。

**问题 2：注定失败的调用先走策略和审批（待确认）。** 查不到可执行定义的调用，不会被立即拒绝，而是先经过策略、审批、守卫，最后才报 `UNKNOWN_TOOL`。因此用户可能被要求批准一个根本不存在、或者已经被限制掉的工具，批准了也不会执行。这出现在三个地方：

- 直接调用不存在的工具；
- PTC 模式下直接调用不存在的名字；
- PTC 程序里调用中途被限制或被替换的工具。

代码注释表明这是有意的设计，但文档没有写。PTC 模式下还有一处不对称：直接调用一个可见的普通工具，会在策略之前就被拒绝。

**问题 3：文档之间的分歧（待确认）。**

- glossary 说作用域“两层、扁平”，作用域注册不会向下继承。代码和子系统文档却让 agent 继承预设作用域的注册和限制，生产中也确实存在这条链。按 glossary 写的模型和代码有 12,320 个用例不一致。
- 预设作用域的 `allow` 限制，会挡掉预设自己注册的工具：预设看得到，它下面的 agent 看不到。两处文档对此说法不一。目前生产中只有 agent 作用域调用 `restrict`，还不会触发。
- 一份管线文档说三个 waterfall 都“may transform a call”，和问题 1 引用的四处文档矛盾。

**观察：不带快照的程序化调用。** 不经过 AgentLoop、不带步骤快照的调用，如果在策略放行之后被同名替换，执行的是新定义。文档对这类调用没有承诺。上游目前只有实验性的 `cua-mcp` 这样调用。

#### 文档没说清的地方

这些地方文档允许两种读法，两版代码都只符合其中一种，所以不算 bug。每种读法都写成规则在真实代码上跑过；哪种是本意要由作者决定。

**Q1：未知工具是否应当弹出审批？** 文档未规定查找顺序。在两版实现上，策略要求询问时，未知工具仍能触发审批，但工具体从不执行。每版 21,000 个输入中，提前拒绝的严格读法有 600 个反例，分派时查找的读法全部接受。单元 1 的探针观察审批答复者是否收到请求。这个用例没有渲染浏览器弹窗。

**Q2：审批期间取消时，拒绝和取消哪个优先？** 两版在这个入口上各有 240 个输入实际发起了审批，服务全部记录为 `cancelled`。没有观察到同时发生取消且服务记录为 `rejected` 的情况，两种优先级仍待作者确认。

**Q3：扩展点能否改写调用身份？** 原版 256 组中，不可改写的读法拒绝 170 组。即使允许三个 waterfall 改写，仍拒绝其中 39 组，涉及守卫替换参数 16 组、替换工具名 23 组。修复版两种读法均全部接受。守卫的违例归入已确认的 #5。

**Q4 和 Q5：子作用域继承哪些注册和限制？** 两版各跑了 89,063 条有效历史。按作用域链判定全部接受。按词汇表的扁平读法，各拒绝 12,320 条。若父作用域自注册的工具对子作用域也免受父过滤器限制，各拒绝 542 条。例子是父作用域设置空允许名单后仍能看到自己的工具，子作用域看不到。扁平和链式读法要求的完整视图不同，彼此不包含。

**PTC 查找顺序。** 两版各跑 7,488 组。要求事先拒绝的读法各拒绝 2,640 组：根调用名称不存在 2,496 组，运行中子工具受限或被替换 144 组。分派时查找的读法全部接受。

**无快照的程序化调用。** 两版各 32 组，文档明确规定的规则全部接受。把准备时身份保证扩展到无快照调用时，各拒绝 6 组。这 6 组都由替换后的定义执行并渲染。

### 3.3 局限

按新版 smh 流程，单元 1–52 和 side-lookup 全部完成了所有步骤：附上游出处的编号规则、两版固定的 trace、模型与真实代码对照、两版独立 judge，以及三路变异测试并说明每个存活变异体。每个单元的模型照原版 `2e39e70` 建，连同 bug，修复版 `254a15c` 是它的 `fixed` 变体；每条编号规则都是 `UnitN/Spec.lean` 中的 Lean 定理：成立的直接证明，原版违反的在原版模型上证明其否定（反例由真实代码复现），并在 `fixed` 变体上证明成立（共 377 条规则定理，其中 26 条在原版上证伪，分布在 15 个单元）。只能通过 Web 或真实 Host 观察的规则，用该用例录制的观察与模型对照、由独立 judge 判定；没有组件入口的 14 个单元同时以该用例作为变异测试的实现。[逐单元进度](docs/SMH-ALIGNMENT.md)

以下是单元 1–4 得出上述调用关卡与工具查找结论时的边界。后续单元对并发、真实 Host 和 PTC 运行时的检查见[逐规格清单](docs/LEAN-MODEL-COVERAGE.md)。

- 真正的 PTC Node 运行时（子进程、沙箱、超时）；
- 并发和交错执行：smh 每次从全新状态顺序回放；
- `tools/post-execute` 之后的结果处理；
- 条件激活（`when`）和预设升级时的作用域换父；
- 运行中改写身份字段。单元 4 后来补充的差分核对了普通 Native 调用和一层 PTC 子调用的 `callId`、根 ID、`agent`、工具集与父引用，但没有测插件在批准后改写这些字段。

具体策略插件的写法是否正确也不在范围内：它们的答复在模型里都被当作外部输入。

### 3.4 建议

目前暂不向上游报告，问题在 [summary.md](summary.md) 内部跟踪。若以后报告：

1. 把问题 1 报给上游，附上两行修复和 smh 复现步骤。
2. 请上游确认问题 2 是否为期望的设计：是的话写进文档；不是的话，让查不到定义的调用在策略之前失败。
3. 请上游统一问题 3 中互相矛盾的文档。

---

## 仓库结构

顶层按用途区分。每种用途之下先按主题、再按单元分目录；单元保留各报告中使用的编号。

| 目录 | 内容 |
|---|---|
| [spec/](spec/README.md) | 从官方文档整理的规则，每个单元一个文件（`spec/<主题>/<单元>.md`），以及性质登记表 [`spec/properties.json`](spec/properties.json) |
| [lean/model/](lean/README.md) | 共享语义模型：`Model/*.lean` 是类型和可执行定义，`Model/Proofs/*.lean` 是关于它们的定理和精化，`Replay.lean` 是回放实测记录的可执行程序 |
| [lean/properties/](lean/README.md) | 每个单元一个 Lean 包（`lean/properties/<主题>/<单元>/`）：`UnitN/Model.lean` 是单元自己的模型，`UnitN/Proofs.lean` 是证明，`Replay.lean` 是实现对照调用的可执行程序 |
| [lean/smh/](lean/smh/) | 引入的 smh 库，版本由 [smh.rev](smh.rev) 锁定 |
| [upstream/](upstream) | Git 子模块，锁定[实验室公开 fork](https://github.com/Catenaris-Labs/deepseek-harness-fork) 中已验证的修复提交 |
| [evidence/](evidence/README.md) | 与真实实现的对照：上游原版的固定提交（`evidence/baseline/`）、共用驱动和检查（`evidence/shared/`）、各单元的探针、测试和补丁（`evidence/<主题>/<单元>/`） |
| [findings/](findings/README.md) | 实现上不成立的 10 处规格，每处一个文件夹 |
| [docs/](docs/) | [PROPERTIES.md](docs/PROPERTIES.md)（自动生成的追溯表：每个性质对应的规则、定理、证据和结论）、[LEAN-MODEL-COVERAGE.md](docs/LEAN-MODEL-COVERAGE.md)、[EVENT-ATOMICITY.md](docs/EVENT-ATOMICITY.md)、[TRUST-BASE.md](docs/TRUST-BASE.md)、[PLAN.md](docs/PLAN.md)，以及保存各单元原始报告的 [history/](docs/history/README.md) |
| [summary.md](summary.md) | Lean 证明了什么，以及实现上不成立的 10 处规格 |
| [site/](site/index.html) | 项目网页：一个中英双语的单页，由 [pages.yml](.github/workflows/pages.yml) 发布到 GitHub Pages |
| [check.sh](check.sh) | 一次运行全部检查：基线、Lean 构建与公理审计、覆盖、性质登记表、录制、崩溃前缀、证书和组件差分 |

按问题查找：

| 想知道的事 | 去哪里 |
|---|---|
| 系统应该满足哪些规则 | `spec/<主题>/<单元>.md` |
| 系统是怎样用数学描述的 | `lean/model/Model/` 和各单元的 `UnitN/Model.lean` |
| 证明了哪些性质、由哪些定理证明 | [docs/PROPERTIES.md](docs/PROPERTIES.md)，再到 `Model/Proofs/` 或 `UnitN/Proofs.lean` |
| 哪些性质在实现上不成立 | [findings/](findings/README.md) 和 [summary.md](summary.md) 第二部分 |
| 模型和实现是怎样对照的 | `evidence/<主题>/<单元>/` 和 `evidence/shared/` |
| 某个单元当初的调查发现了什么 | `docs/history/<主题>/<单元>.md` |

一个单元的文件按用途分布在：

| 用途 | 位置 |
|---|---|
| 从文档整理的规则 | `spec/<主题>/<单元>.md`（24 个单元；其余单元的规则写在历史报告里） |
| 语义模型 | `lean/properties/<主题>/<单元>/UnitN/Model.lean` |
| 证明 | `lean/properties/<主题>/<单元>/UnitN/Proofs.lean` |
| 回放程序 | `lean/properties/<主题>/<单元>/Replay.lean` |
| 输入空间、探针和 smh 配置 | `evidence/<主题>/<单元>/domain*.json`、`probe.ts`、`smh.json` |
| 集成测试和组件对照 | `evidence/<主题>/<单元>/*.e2e.ts`、`compare-*.mjs`、`run.sh` |
| 差异归类、已审阅基线、溯源链接、变异补丁 | `evidence/<主题>/<单元>/triage.py`、`baseline*.json`、`trace.json`、`bugs/` |
| 已验证修复 | `upstream/` 子模块锁定实验室 harness 的修复提交。各单元保留历史 diff 快照，供查阅和独立复现。 |
| 原始报告 | `docs/history/<主题>/<单元>.md` |

smh 的原始报告（`report*.json`）和变异日志（`mutate.*`）不提交，可用下文的命令在本地生成。各单元报告目前只有中文版。

### 按主题列出的单元

**gate** · 工具调用关卡、可见性与调用身份

| 目录 | 内容 |
|---|---|
| [unit1-gate/](docs/history/gate/unit1-gate.md) | 单元 1：单次调用的策略、审批、守卫与取消 |
| [unit2-visibility/](docs/history/gate/unit2-visibility.md) | 单元 2：工具作用域、继承、限制与步骤快照 |
| [unit3-ptc/](docs/history/gate/unit3-ptc.md) | 单元 3：代码模式下的直接调用与工具子调用 |
| [unit4-args/](docs/history/gate/unit4-args.md) | 单元 4：实际执行、会话日志与结果观察者的一致性 |
| [unit12-tool-removal/](docs/history/gate/unit12-tool-removal.md) | 后续复查：运行中移除工具和停用会话投影服务 |
| [unit26-call-identity/](docs/history/gate/unit26-call-identity.md) | 工具调用的执行与审计归属 |
| [unit37-hook-identity/](docs/history/gate/unit37-hook-identity.md) | 可信插件的调用身份与审批绑定 |
| [unit49-tool-contract/](docs/history/gate/unit49-tool-contract.md) | 固定版本的工具契约选择 |
| [side-lookup/](docs/history/gate/side-lookup.md) | 附带检查：注册表在调用准备和执行之间发生变化 |

**isolation** · 沙箱、网络、会话授权与 PTC 限制

| 目录 | 内容 |
|---|---|
| [unit6-sandbox-failure/](docs/history/isolation/unit6-sandbox-failure.md) | 单元 6：Bash 沙箱不可用时拒绝执行的 Lean 模型与进程集成测试 |
| [unit7-session-isolation/](docs/history/isolation/unit7-session-isolation.md) | 单元 7：会话额外写权限隔离、撤销与逐调用策略快照 |
| [unit8-network-isolation/](docs/history/isolation/unit8-network-isolation.md) | 单元 8：macOS Seatbelt 下 Bash 的回环端口允许列表 |
| [unit24-web-identity/](docs/history/isolation/unit24-web-identity.md) | 端到端：owner 与查看者的审批和文件下载授权边界 |
| [unit25-revocation/](docs/history/isolation/unit25-revocation.md) | 会话授权撤销、下载快照、运行中任务与文件版本一致性 |
| [unit44-ptc-budgets/](docs/history/isolation/unit44-ptc-budgets.md) | Node PTC 输出预算与运行期限 |
| [unit50-ptc-network/](docs/history/isolation/unit50-ptc-network.md) | Node PTC、固定资源代理与非回环目的端 |
| [unit51-ptc-admission/](docs/history/isolation/unit51-ptc-admission.md) | Node PTC 启动与宿主回调上限 |

**approval** · 用户审批与自动审核

| 目录 | 内容 |
|---|---|
| [unit5-approval-binding/](docs/history/approval/unit5-approval-binding.md) | 单元 5：单次审批绑定和取消后的迟到答复 |
| [unit9-web-approval/](docs/history/approval/unit9-web-approval.md) | 后续复查：真实 Web 审批的并发请求与断线恢复 |
| [unit10-auto-review-switch/](docs/history/approval/unit10-auto-review-switch.md) | 后续复查：同一轮切换 Auto review 与派发前取消 |
| [unit11-auto-review-reload/](docs/history/approval/unit11-auto-review-reload.md) | 后续复查：同一轮重载 Auto review 插件后的工具执行 |
| [unit15-approval-recovery/](docs/history/approval/unit15-approval-recovery.md) | 端到端：Web 审批刷新恢复、多窗口抢答和迟到答复 |
| [unit16-auto-review-failure/](docs/history/approval/unit16-auto-review-failure.md) | 端到端：Auto review 技术失败、人工接续和同轮后续审核 |
| [unit23-approval-host-crash/](docs/history/approval/unit23-approval-host-crash.md) | 端到端：Host 崩溃后的旧审批答复与审批审计终态 |
| [unit52-ptc-child-consent/](docs/history/approval/unit52-ptc-child-consent.md) | PTC 父程序与子工具的独立审批 |

**turns** · 提交、队列、停止与模型重试

| 目录 | 内容 |
|---|---|
| [unit13-prompt-dedup/](docs/history/turns/unit13-prompt-dedup.md) | 端到端：并发提交和受理回执丢失时的任务去重 |
| [unit14-queue-claim/](docs/history/turns/unit14-queue-claim.md) | 端到端：队列编辑、移除和插话与领取的并发验证 |
| [unit17-stop-boundary/](docs/history/turns/unit17-stop-boundary.md) | 端到端：分派前停止、取消运行中的 Bash 和迟到模型输出 |
| [unit18-model-stream-retry/](docs/history/turns/unit18-model-stream-retry.md) | 端到端：模型流失败、重试、输出截断和用户停止 |
| [unit42-manual-retry/](docs/history/turns/unit42-manual-retry.md) | 供应商故障、停止与手动重试 |
| [unit43-external-stop/](docs/history/turns/unit43-external-stop.md) | 停止一个不响应取消的外部工具 |
| [unit46-stop-crash-redelivery/](docs/history/turns/unit46-stop-crash-redelivery.md) | 断线、同请求重投、停止与崩溃的组合 |

**recovery** · 崩溃恢复、工具结果与后台任务

| 目录 | 内容 |
|---|---|
| [unit19-tool-job-results/](docs/history/recovery/unit19-tool-job-results.md) | 端到端：Native 与 Node PTC 并行调用及后台任务的结果归属 |
| [unit20-result-stream-recovery/](docs/history/recovery/unit20-result-stream-recovery.md) | 端到端：回复与工具结果在断线、刷新及切换会话后的恢复 |
| [unit21-host-crash-recovery/](docs/history/recovery/unit21-host-crash-recovery.md) | 端到端：Host 崩溃冷恢复、领取后丢失请求与工具结果未知 |
| [unit32-call-restart/](docs/history/recovery/unit32-call-restart.md) | 重启后继续会话与恢复工具卡片 |
| [unit33-interrupted-step/](docs/history/recovery/unit33-interrupted-step.md) | 同轮复用 callId 时恢复尚未落盘的第二个结果 |
| [unit34-unstarted-step/](docs/history/recovery/unit34-unstarted-step.md) | 同轮复用 callId，第二步已声明但尚未启动 |
| [unit38-job-host-crash/](docs/history/recovery/unit38-job-host-crash.md) | 后台 Job 跨 Host 崩溃 |
| [unit39-torn-result/](docs/history/recovery/unit39-torn-result.md) | 日志撕裂与结果未知后的再次提议 |
| [unit40-job-follow/](docs/history/recovery/unit40-job-follow.md) | 后台输出断线续读 |

**agents** · 子 agent 与调用 ID 复用

| 目录 | 内容 |
|---|---|
| [unit27-concurrent-lineage/](docs/history/agents/unit27-concurrent-lineage.md) | 多 agent 并发与 PTC 调用层级 |
| [unit28-sibling-agents/](docs/history/agents/unit28-sibling-agents.md) | 同一父 agent 下的子调用归属 |
| [unit29-sibling-cancel/](docs/history/agents/unit29-sibling-cancel.md) | 兄弟子会话复用调用 ID 时的取消与迟到结果 |
| [unit30-child-rewake/](docs/history/agents/unit30-child-rewake.md) | 取消后唤醒同一子会话并复用调用 ID |
| [unit31-same-turn-calls/](docs/history/agents/unit31-same-turn-calls.md) | 同一轮内复用工具调用 ID |

**ui** · 工具卡与历史记录的 Web 分页

| 目录 | 内容 |
|---|---|
| [unit35-paged-card/](docs/history/ui/unit35-paged-card.md) | 未启动工具卡的分页恢复 |
| [unit36-paged-unknown/](docs/history/ui/unit36-paged-unknown.md) | 已执行工具的未知结果如何分页恢复 |
| [unit41-live-pagination/](docs/history/ui/unit41-live-pagination.md) | 长历史分页与实时消息 |

**delivery** · 文件交付

| 目录 | 内容 |
|---|---|
| [unit22-file-delivery/](docs/history/delivery/unit22-file-delivery.md) | 端到端：文件交付归属、预览下载、失败状态与冷启动恢复 |
| [unit45-large-delivery/](docs/history/delivery/unit45-large-delivery.md) | 大文件交付的整文件读取边界 |
| [unit47-helper-delivery/](docs/history/delivery/unit47-helper-delivery.md) | 本机受控文件服务的交付 |
| [unit48-desktop-handoff/](docs/history/delivery/unit48-desktop-handoff.md) | macOS 桌面应用接手交付 |

## 共享模型与实测回放

52 个单元和 side-lookup 都有接收任意会话或路由 Host 事件的精化。每个已登记的指定输入协议也都有完整事件版本。61 条中有 18 条直接投影到目标状态机，43 条还保留影响单元的领域状态。后者遇到协议内输入，用单元原来的转移更新本地状态；遇到重启等外部输入，从领域状态恢复单元读值。Lean 检查每个解码器是否覆盖编码器的输出，以及解码所得输入能否还原原事件。例如，调用声明前后，回调列表都可以为空，但收到同一个回调会产生不同结果。Lean 证明了只看原列表的机器无法区分这两种情况。[完整事件转移与反例](lean/model/Model/ProtocolExecution.lean) · [逐单元清单](docs/LEAN-MODEL-COVERAGE.md#protocol-consumers)

58 条指定输入协议逐项有了任意路由 Host 序列上的重放定理。50 条组件精化也逐项有了替换定理。客户端可以根据当前 Host 和组件公开状态选择下一步，也可以把组件结果写回 Host。两种组件实现面对相同输入，每个前缀后的整个 Host 状态相等，向 Host 发出的操作序列也相同。用原 Host 重放这些操作即可还原其状态。只输入原生事件时，这些事件会原样传递。按会话安装的实例还接收显式组件输入，并区分持久、随进程重启、随调用退役三种生命周期。8 条组件规格另有固定的原生事件解码，能把具体组件独立重放的结果与 Host 已有字段直接对照。单元 15 证明了两次不同代际的窗口挂载会留下相同的 Host 日志，随后哪个答复有效还取决于网关的挂载输入。[Host 组合证明](lean/model/Model/HostContext.lean) · [逐规格定理](docs/LEAN-MODEL-COVERAGE.md#protocol-consumers)

实时文本只接受来自已声明、仍在运行且尚无结果的调用。PTC 的超时信号也要求调用仍在运行。声明前迟到的超时信号不会关掉随后新建调用的回调通道。已登记的后台任务有独立的生命周期。真实 Web Host 停掉发起调用的子 agent 后，同一任务仍能追加非空输出；任务自身结束后，再写也会保留原缓冲区。冷重启会清除内存中的生产者。分页及日志事件允许在恢复时到达。[准入规则](lean/model/Model/Session.lean) · [生命周期定理](lean/model/Model/FullSession.lean) · [Host 回归](evidence/shared/system-stop.e2e.ts)

对已经登记的调用，只要观察期间每个调用键对应固定的调用位置和审批 ID，Lean 证明，从 Host 日志投影出的审批决定、子调用阶段和指定会话的队列，与 `Model.system` 在任意答复、领取、停止、完成序列后完全相同。另一个定理允许后续轮次或步骤复用 ID。待批且在运行的旧调用被停止后，任意会话事件都保留旧卡的取消结果及审批决定，父会话只能看到中止通知或暂时没有通知。[日志投影](lean/model/Model/JournalSystem.lean) · [ID 复用后的停止性质](lean/model/Model/RetiredCall.lean)

会话模型还记录批次准入和执行身份。原版写入器可产生无法回读的日志，修复版在分派前整批拒绝重复 ID。对可信扩展赋值的情形，模型从赋值顺序推导工具体和结果观察者的名字、参数，再与同一调用声明核对。单元 4 对两个基线各自验证全部 256 种插件动作组合。[执行策略](lean/model/Model/SessionExecution.lean) · [单元 4](docs/history/gate/unit4-args.md)

Host 按会话路由事件。会话内用轮次、步骤、工具调用 ID 定位声明，用审批 ID 定位答复。一次冷恢复同时归还已领取的消息、按原 ID 结算待批审批，并从同次调用的启动或声明补回未完成卡片。会话还记录已打开的附件响应。Lean 证明旧调用的迟到消息会保留新调用和新审批，打开后替换路径也会保留已选响应的版本与字节。对任意有限条新建 PTC 调用，Lean 证明每层保留直接父调用和根 ID。单元 27 的真实 Web Host 实测已注册的组合到第四层。在要求逐层审批的策略下，缺少任意一层的批准都无法写入。六种 ID 在字符串边界都需要显式构造。[会话定理](lean/model/Model/Session.lean) · [PTC 回归](docs/history/agents/unit27-concurrent-lineage.md) · [类型检查](evidence/shared/check-lean-models.py)

受限命令模型跟踪启动阶段、启动时取得的目录授权、TCP 代理路由、交付清单及已打开的响应。停止待批子调用后，原调用不能再发起写文件或代理转发。生产 HTTP 路由的 1,408 条差分由 Lean 从原始字节计算 SHA-256。另一个模型区分已打开的文件描述符、路径当下指向的文件和已复制的快照。真实文件与 TCP 对端在替换、覆写、抓取快照、从两个来源发送和半关闭这六步的全部 720 种顺序下逐步核对。目录授权另跑单元 7 的真实写入，端口授权另跑单元 8 的原生 Seatbelt 与回环服务。Lean 定理覆盖这些可观察行为，部署证据对应清单中的操作系统和配置。[服务定理](lean/model/Model/ServiceLaws.lean) · [文件描述符模型](lean/model/Model/DescriptorIO.lean) · [部署结果](docs/LEAN-MODEL-COVERAGE.md#受限执行与文件服务的部署回归)

文件服务进程模型跟踪 inode 表、路径指向、TCP 已接收写入、尚未读出的字节和读端 EOF。指定文件的命令写入要经过 Host 授权；向指定对端转发成功后，进程才会将原文件描述符的内容放入发送队列。Lean 对任意有限时序、字节值、读取长度和中间的 Host 事件证明字节守恒。另以真实文件和回环 TCP 比较了 720 种发送、分段读取和半关闭顺序的 4,320 个检查点，包含 FIN 已发但仍有未读数据。单元 1 的 Lean 证书穷举守卫数至多为三的全部 21,000 个输入，核对真实探针的七个输出字段与延后查找工具的策略。单元 7、8 的真实探针结果被构造成 Lean 全函数，由内核对全部 24 种目录配置、80 种 macOS Seatbelt 配置逐项证明相等。[进程与 Host 边界](lean/model/Model/ProcessIO.lean) · [全域录制证书](evidence/shared/check-kernel-recordings.py)

八组录制分别在零补丁 `2e39e70` 和修复版上执行，每边 2,909 条序列、16,785 个检查点。SDK 审批、队列领取、已发布后台任务、真实 Web Host 停止四组在两个版本上一致。其余四组出现差异的是复用卡片 ID 的 136/176 条、已领取请求恢复的 60/180 条、队列和审批联合恢复的 630/1,416 条、缺少启动记录的卡头 2/4 条。驱动逐一核对发生差异的序列。其余组件差分和 Chrome 用例的基线见逐规格清单。[双基线驱动](evidence/shared/check-recorded-cases.py) · [Web Host 用例](evidence/shared/system-stop.e2e.ts)

**崩溃一致性。** 持久化层可能暴露会话日志的任意记录前缀：已完整写入的批次，以及 JSONL 被截断的末尾帧中已经完整的记录。冷启动把修复记录作为一个新批次追加，这一批也可能被截断。扫描在每个基线上取 60 种 Web Host 停止调度（父子两个会话）、6 种插话场景和 60 种 await 点交错调度的最终日志，用该版本自己的 `openTurnClosers` 和 inbox 投影逐个打开每个记录前缀及每个部分修复，检查回合都已结束、审批都有决定、声明的调用都有结果、再次打开不追加记录、已受理的消息除非被用户删除都仍在、任务登记都有结算。修复版也执行 jobs-local 的可写恢复逻辑，要求第 8–10 项计数均为 0。原版上第 10 项出现 200 次，另有第 2 项的已领取消息丢失（627 次）和第 6 项的未决审批（305 次）。出现其他任何违反，检查即失败。逐事件清单记录了哪些操作会写多条记录、记录之间是否隔着 `await`，以及各自的证据。[事件原子性](docs/EVENT-ATOMICITY.md) · [扫描脚本](evidence/shared/crash-prefix-sweep.ts)

**await 点交错。** 共享模型把每个事件看作一步完成，而 Host 会在 `await` 处挂起一个操作、同时处理别的请求。一组真实 Web Host 测试让一条消息停在领取与写入 `user/message` 之间的五个 `await` 点，以及提交准入中，期间完成新提交、插话提交、同 ID 重试、队列改插话和停止，再放行。Lean 模型重放两条基线上的全部 60 种调度，结算后的队列、已写入的消息、回合结束原因和重试回执逐项一致。不含停止的调度都等于“其他请求在消息写入之后到达”（`window_without_stop_linearizes`）；原版在全部 25 种窗口内停止调度中丢失输入（`stop_in_window_not_linearizable`）。修复版在关闭步骤或回合前把输入放回原队首，25 种结果都等于领取之前停止（`restoring_cancel_is_cancel_before_claim`）。其余 35 种调度两版一致。[交错模型](lean/model/Model/AwaitWindow.lean) · [Web Host 测试](evidence/shared/await-interleavings.e2e.ts) · [第 10 项](findings/10-cancel-drops-claimed-prompt/README.md)

**有界活性。** 四条 Lean 性质说明环境给出指定集合中的一个事件后会发生什么。任意历史之后再重启一次，已受理的消息在队列中或已记录，再经过一次正常回合一定已记录。答复、停止所属调用或重启都会给待定审批一个决定，且决定之后不再改变。停止的调用在下一次完成或重启时以 `aborted` 结束。后台任务在结算或重启时进入终态，之后的输出不再改变它。两个版本行为不同的性质，原版另有反例定理。这些性质都不假设环境最终会行动。[有界活性](lean/model/Model/Liveness.lean)

可用下面的命令在本地查看单元的规则、Lean 声明和上游源码位置。

```sh
../semantic-modeling-harness/bin/smh trace view evidence/gate/unit1-gate/trace.json --root upstream --out /tmp/unit1-trace.html
```

### 语义模型的范围

在范围内：工具调用关卡、可见性、PTC、审批、队列与领取、回合与步骤边界、冷恢复、子代理与 PTC 父子关系、后台任务生命周期、文件交付、受限命令准入、回环网络和 Web 工具卡。这些部分的 Lean 模型都接到共享会话和 Host 日志上；补丁改变行为的地方，两个基线都有真实实现的证据。

不在范围内：上下文压缩、模型流的内容与时序、远程访问与 SSH 文件系统、设置、除调用身份以外的插件行为，以及 Windows PowerShell 工具。沙箱只建模到准入条件和进程 I/O。内核与文件系统的实现作为假设列在信任基础中，Linux 和 Windows 沙箱后端也是如此，它们没有部署证书。有限域内核证书覆盖单元 1、4、5、7、8、21、23、25、31；其余单元依靠证明、录制和差分。

日志到系统模型的投影假设调用的公开 ID 等于工具调用 ID、同一会话内审批票据唯一、领取都来自同一个 inbox；ID 复用在会话层另有证明。[信任基础](docs/TRUST-BASE.md)

## 复现

需要 Git、Node.js 24.9 或更新版本、Python 3，以及 Lean 4.36.0（通过 [elan](https://github.com/leanprover/elan) 安装，确保 `lake` 在 `PATH` 里）。

在本仓库根目录初始化公开的 harness 子模块，安装依赖并获取 smh。

```sh
sh evidence/baseline/init-submodule.sh
(cd upstream && npx -y pnpm@11.28.5 install --frozen-lockfile)

git clone https://github.com/Catenaris-Labs/semantic-modeling-harness.git ../semantic-modeling-harness
git -C ../semantic-modeling-harness checkout --detach "$(cat smh.rev)"
```

然后先构建单元的 Lean 包，再在单元的证据目录里运行检查。以单元 1 为例：

```sh
(cd lean/properties/gate/unit1-gate && lake build)
cd evidence/gate/unit1-gate
../../../../semantic-modeling-harness/bin/smh check smh.json \
  --semantics '../../../lean/properties/gate/unit1-gate/.lake/build/bin/unit1-semantics late' \
  --report report.late.json
```

其余单元的命令和预期结果见 `docs/history/` 下各单元的报告。变异测试尽可能使用隔离的工作区副本，若原地修改文件则会在结束时恢复。运行期间请保持 `upstream/` 不变。

原版 Host 的提交由 [original.rev](evidence/baseline/original.rev) 指定。修复版由 proof 的 [upstream/](upstream) 子模块指针锁定。可在根目录查看修复历史并运行全检。

```sh
git -C upstream log --oneline --reverse "$(cat evidence/baseline/original.rev)..HEAD"
./check.sh
```

后续修复及对应的 TypeScript 测试直接提交到实验室的 harness 仓库。先将修复提交推到该仓库，再在 proof 暂存新的 `upstream/` 指针，运行全检后提交指针。

`check.sh` 会核对子模块指针、源码树和原版提交的祖先关系，构建所有 Lean 单元，审计共享模型和 53 个单元工程的定理依赖，检查共享精化，用 upstream 工作区已安装的 pnpm 及其离线缓存分别构建原版和修复版 Host（按提交号缓存，见下文），在两个基线上回放八组实测记录并核对插话日志截断后的交付，用各基线自己的冷恢复逐个打开已导出 Host 日志的全部记录前缀，再运行 Lean 与 TypeScript 的组件差分。单元 1 和 7 的内核证书默认运行，macOS 另跑单元 8 的 Seatbelt 证书。单元 8 仅验证 macOS Seatbelt 的参考配置。固定版本的上游还提供 Linux bwrap、Landlock 和 Windows restricted-token/ACL 后端，这三个后端尚无对应部署证书。在非 macOS 上会看到 `SKIPPED` 和末尾的跳过清单；`REQUIRE_ALL_CERTIFICATES=1 ./check.sh` 要求全部运行。[上游平台选择](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/sandbox/sandbox-local/README.md#runner-selection) · [信任基础与部署证据](docs/TRUST-BASE.md)

构建好的 Host 按 Git 提交号缓存在 `~/.cache/deepseek-harness-proof/hosts/`（两个基线约 6 GB；`HOST_CACHE=<目录>` 可改位置）。只有记录的提交号和 Node 版本都一致时才复用缓存。每次运行前先用 `git checkout --force` 和 `git clean -fd` 重置检出，保留被忽略的依赖和构建产物，再通过与全新构建相同的干净检出检查。其他提交号的缓存会被删除，除非另一个检查正在使用。`HOST_CACHE=off ./check.sh` 仍按原方式构建临时 Host。原版在子进程中录制，与修复版同时进行；两者不共用 Host、目录和端口，两版输出要等都结束后才比较。Lean 精化、性质登记、内核证书和组件差分也与录制并行。并行部分的输出在录制之后打印，每一节都显示耗时，最后显示总耗时。在参考机器上，缓存命中时完整运行约三分钟；没有缓存、也不并行时约十二分钟。

默认检查还为批次处理（31）、队列与审批恢复（21、23）、文件版本响应（25）、SDK 审批绑定（5）生成内核证书。有修复的单元分别运行原版与修复版。[输入域与上限](docs/LEAN-MODEL-COVERAGE.md#新增有限域证书)

其余有限域检查、变异测试和浏览器回归命令见各单元报告。
