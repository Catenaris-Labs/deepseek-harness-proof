# 计划：验证 DeepSeek Harness 的工具调用关卡

> 这是项目进行过程中的计划和环境记录；其中“计划”部分写于检查之前。“做法”一节已按项目最终采用的两阶段方法更新（2026-11-29），其余内容保留原样。最终结论见 [README](../README.zh-CN.md)。

## 目标

对 `deepseek-ai/deepseek-harness`（提交 `2e39e70`，2026-11-18）的工具调用关卡，做三件事：

1. 用 Lean 写语义模型，并证明关于权限的定理。
2. 用 semantic-modeling-harness（smh）的[项目锁定版本](../smh.rev)检查模型和真实的 TypeScript 代码是否一致。
3. 把发现的差异逐条归类，判断是代码的 bug、模型写错了，还是检查本身的配置问题，然后报告。

光有定理不够：定理证明的是模型，模型和代码不一致时，证明对代码没有意义。smh 补上的就是这一步。

## 做法

按 smh 自带的 skill（`skills/semantic-modeling/SKILL.md`）的流程做，有几条原则：

- **阶段一：先把代码如实写成语义模型。** 逐个函数、逐个状态机，用 Lean 描述 TypeScript 代码实际怎么做，包括它的 bug；再用 smh 在同一组输入上核对模型和真实代码。这一阶段的不一致说明模型写错了，改模型时要写明理由和证据。
- **阶段二：再从文档写规格并证明。** 读官方文档和测试，写出编号规则（R1、R2…）并注明出处，证明语义模型满足这些规则。规则在模型上不成立时，把反例拿到真实代码上复现，复现了才算代码的 bug。不允许为了让证明通过而放宽规格。
- **不改被测代码。** 发现 bug 就附上反例报告。
- **probe 里不放逻辑。** probe 只负责把 JSON 翻译成对真实代码的调用，再把结果翻译回来。
- **报告只说实际检查过的内容。** 写明用例数、穷举还是随机、比较了哪些字段、哪些依赖是桩。

## 环境准备（阶段 0，已完成，2026-11-20）

- **上游代码**：已克隆到 `upstream/`，检出 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。
  - 依赖用 `npx -y pnpm@11.28.5 install --frozen-lockfile` 安装。本机没有全局的 pnpm，也没有 corepack。
  - `vitest run packages/core/tools packages/core/tool-executor-ptc` 跑了 13 个测试文件、489 个测试，全部通过。
- **Node**：本机是 v26.13.1，满足上游要求的 ≥24.9。
  - probe 要用 `upstream/node_modules/.bin/tsx` 来运行，因为 Node 自带的类型剥离不能解析 workspace 包名。
  - 已确认 tsx 能导入 `@deepseek-ai/dsh-tools` 和它的 `src/pipeline.ts`。
  - probe 放在本项目的单元目录里，用相对路径导入 `upstream/packages/...` 下的源码。
- **初版 smh 环境**：当时直接用 `../semantic-modeling-harness/bin/smh`（提交 `ebb170b`，版本 0.1.0），没有用 pip 安装。用 Python 3.9.6 跑它自带的 gate 例子，结果全部通过。 初版使用迁移前的仓库地址。该提交现可在 VeriInfra-Lab 仓库查阅，当前复跑按项目锁定版本执行。[历史提交](https://github.com/VeriInfra-Lab/semantic-modeling-harness/commit/ebb170b16cb37734a30a2284c59d412857c6ad43) · [当前版本](../smh.rev)
- **Lean**：已用 elan 装在 `~/.elan`，版本 4.36.0，但默认不在 PATH 里，运行前要先执行 `export PATH="$HOME/.elan/bin:$PATH"`。
  - smh 的 `lean/` 库已复制到 `smh-lean/`，并且 `lake build` 成功。
  - 另外写了一个小 Lean 工程，通过 `path` 依赖 `smh-lean/`，能编译并按 smh 的协议正确应答。

## 要建模的单元

smh 一次只检查一个单元：一个函数、一个类，或者一个模块接口。所以整道关卡要拆开。每个单元单独放一个目录，包含 `RULES.md`、`domain.json`、`probe.ts`、`lean/`、`smh.json` 和 `trace.json`。

### 单元 1：单次调用的放行（`pipeline.ts` 的 `prepare` 和分派）

- **输入**：工具是否可执行、执行器是否拒绝、策略链结果（allow / deny / cancel / ask）、审批服务是否存在及其答复、是否属于某个 agent、守卫列表、各阶段是否取消、包装层是否调用 `next()`。
- **输出**：准备结果（dispatch / post-result / final-result），以及工具本体是否执行。
- **probe**：用真实的 pipeline，把策略、审批、守卫都换成按 `input` 返回的桩，工具本体换成只做记录的假工具。
- **domain**：先用有限范围穷举，守卫列表至少到 3 个，以便覆盖“只看前两个守卫”这类 bug。
- **定理**：
  - 拒绝或取消不会被翻盘，任何一个守卫拒绝都不执行；
  - 守卫只会让限制更紧，和注册顺序无关；
  - ask 只有在审批服务存在、属于某个 agent、答复为 `allowed-once` 时才可能执行；
  - 审批通过后仍要过守卫。

### 单元 2：工具可见性（`index.ts` 的 `view` 和 `restrict`）

- 做成状态机：每一步是注册全局工具、在作用域里注册、加一条限制、建子作用域、查询可见性中的一种。每个用例从全新状态回放。
- **定理**：
  - 继承来的工具可见，当且仅当每一条限制都放过它；
  - 限制只会叠加，和顺序无关；
  - 作用域自己注册的工具不受限制影响，这是文档写明的设计。

### 单元 3：代码模式（`tool-executor-ptc` 的 `reject` 和 `ptc.ts` 的子调用）

- **定理**：
  - 不是子调用、名字又不是 `run_code` 的调用，不会执行；
  - 子调用同样受策略、守卫和审批约束。
- probe 要实际走一遍程序发起子调用的路径，不能只调用 `reject`。

### 单元 4：参数一致性（`batch.ts` 的日志和执行时的参数）

- 文档说执行前的检查不能改参数，否则历史、审计、界面和执行会对不上。读代码时怀疑：`arguments` 字段只在 TypeScript 类型上是只读的，运行时并没有强制。
- **domain**：每个监听器的动作，可以是不动、替换成某个值、或者修改参数内部。
- **observe**：执行时拿到的参数，和日志里记录的参数。
- 这一步要用真实代码确认这个怀疑是否成立。目前它**只是猜测，还没有跑过**。
- 文档本身也不一致，单元 4 要一并说明：README 和 `docs/subsystems/tools.md` 第 572 行说 pre-execute 不能改参数；但 `docs/tool-execution-pipeline.md` 写的是“the three waterfalls may transform a call”。

### 附带检查（不写定理，只用 smh 观察）

- 不存在的工具会不会走完审批才报错（会不会让用户批准一个根本不存在的工具）。
- 工具在准备和执行时各查找一次：两次查找之间注册表如果变了，执行的会不会是另一个定义。可以在单元 1 或单元 2 的步骤里插入一个“注销或重新注册”的步骤来测试。

## 每个单元的步骤

1. 写 `RULES.md`：先根据文档写，再读代码补充；有歧义的地方记成问题。
2. 写 `domain.json`：先写有限的版本做穷举，再放宽成无界类型做随机测试。
3. 写 `probe.ts`。
4. 写 Lean 模型，用 `Smh.serve` 运行。证明定理，不允许留下 `sorry`；直接运行的函数就是证明定理的那个函数，不用 `implemented_by` 或 `partial`。
5. 写 `trace.json`，指向 `2e39e70` 里的源码行，然后运行 `smh trace pin`。
6. 运行 `smh check smh.json --report report.json`。退出码 2 不算通过。
7. 逐条归类反例。分完类后保存为 baseline。
8. 证明这个检查确实能发现错误：
   - 在模型里故意打破一条规则，确认 check 会失败；
   - 写 3 到 10 个贴近现实的 bug 补丁，运行 `smh mutate --patch`；
   - 再运行 `smh mutate --source` 生成变异体；
   - 对每个存活的变异体，都要说明它为什么没被发现。

   可以参考的现实 bug：审批通过后跳过守卫；ask 不检查 agent；只看前两个守卫；多条限制取并集而不是交集；子调用不经过 `prepare`。

## 进度安排

| 阶段 | 内容 | 产出 |
|---|---|---|
| 0 | 环境准备（已完成） | `upstream/`、`smh-lean/` |
| 1 | 单元 1（已完成，见 [docs/history/gate/unit1-gate.md](history/gate/unit1-gate.md)） | 第一套完整的模型、定理、check 和 mutate 结果 |
| 2 | 单元 4（已完成，见 [docs/history/gate/unit4-args.md](history/gate/unit4-args.md)） | 已确认：参数和工具名都能被扩展点替换，执行和日志不一致；两行修复已验证 |
| 3 | 单元 2（已完成，见 [docs/history/gate/unit2-visibility.md](history/gate/unit2-visibility.md)）、单元 3（已完成，见 [docs/history/gate/unit3-ptc.md](history/gate/unit3-ptc.md)） | 可见性：和 `tools.md` 完全一致，glossary 过时（Q4），祖先限制的范围有歧义（Q5）。代码模式：没有绕过；Q1 在 PTC 下多出两处，包括让用户审批一个注定失败的子调用 |
| 4 | 附带检查和汇总报告（已完成，见 [docs/history/gate/side-lookup.md](history/gate/side-lookup.md) 和 [总报告](../README.zh-CN.md)） | 模型发起的调用在注册表变化时是安全的；不带快照的程序化调用会执行新定义（观察，不算违规） |

单元 4 排在第二，因为它最可能产出实际发现，团队也在等这个结论。

## 不在范围内

- 执行之后的检查（`tools/post-execute`）和结果处理。
- 并发调度和交错执行：smh 每次从全新状态逐个回放，不探索并发。
- 命令行工具自己的沙箱和提权规则。
- 具体某个策略插件是否写得对：插件的答复在模型里都当作外部输入。

## 需要团队确认

1. 以上各单元的规则描述，是不是你们想对外表达的意思。
2. **Q1（单元 1 发现）**：不存在的工具会先走完策略、审批和守卫，最后才报 `UNKNOWN_TOOL`，所以用户可能被要求批准一个根本不存在的工具。代码注释说这是有意的设计，文档没有写。这是期望的行为吗？
3. **单元 4 已确认参数和工具名都能被替换**（执行和日志、审计不一致，包装层的替换还能绕过审批和守卫）。是作为“文档与实现不一致”报给上游（附两行修复），还是带着前提去证明，或者两样都做？另有 Q3：`tool-execution-pipeline.md` 说三个 waterfall “may transform a call”，和其他文档矛盾。
4. **Q4（单元 2）**：`docs/glossary.md` 说作用域“两层、扁平”，作用域注册不会向下继承；代码和 `tools.md` 却让 agent 继承预设作用域的注册和限制。glossary 是不是该更新？
5. **Q5（单元 2）**：预设作用域的 `allow` 限制，会挡掉它自己注册、再被 agent 继承的工具（预设自己看得到，agent 看不到）。这是有意的吗？目前生产里没有预设作用域调用 `restrict`，所以还不会触发。
6. **Q1 在 PTC 下的延伸（单元 3）**：程序运行中途被限制或同名替换的工具，子调用仍会先过策略和审批，用户可能被要求批准一个批准了也不会执行的调用。和 Q1 一起决定。
7. 最终报告给谁看，用中文还是英文。
