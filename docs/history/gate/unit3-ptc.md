# 单元 3 报告：代码模式（PTC）下的工具调用

被测对象：`deepseek-ai/deepseek-harness` 提交 `2e39e70`。挂载真实的 `PtcExecutor`，一个模型调用走真实的 `ctx.tools.execute()`，并带上 `ctx.tools.resolve()` 给出的步骤快照，和 AgentLoop 一样。

## 结论先说

**在“工具会不会被执行”这件事上，代码完全符合文档，没有发现绕过。**

- 直接调用别的工具不会执行，也不会启动程序。
- `run_code` 本身要过策略；每个子调用都要过策略、审批和守卫。
- 被限制掉的工具在程序里没有绑定。
- 程序运行中途加的限制或同名替换，会挡住之后的子调用，也不会改去执行替换上来的注册。
- 取消之后，后面的子调用不会开始。

在所有 7,488 个用例里，执行的工具本体都和严格的模型一致。

**和单元 1 的 Q1 是同一个现象，在 PTC 下出现在两个新的地方**：一个最终注定失败的调用，会先经过策略、审批和守卫，然后才报 `UNKNOWN_TOOL`。

- **(a) 直接调用一个不存在的名字**：策略和守卫都会看到它（2,496 个用例）。
- **(b) 程序里调用一个中途被限制掉、或被同名替换掉的工具**：策略和守卫照样看到这个子调用，然后报 `UNKNOWN_TOOL`（144 个用例）。其中 48 个用例里，**用户会被要求审批这个子调用**，可即使批准了，它也不会执行。

另外，同样是“不能直接调用”，两种情况的处理不对称：

- 直接调用一个**可见的**普通工具（例如 `echo`），执行器在策略之前就拒绝；
- 直接调用一个**不存在的**名字，却要先走完策略和守卫。

原因在 `pipeline.ts` 的 `createExecution`：执行器的拒绝（`reject`）只对查得到定义的名字生效，查不到的名字“retain dispatch-stage handling”。

## 文件

| 文件 | 内容 |
|---|---|
| [RULES.md](../../../spec/gate/unit3-ptc.md) | 规则 P1–P7（逐条注明出处） |
| [domain.json](../../../evidence/gate/unit3-ptc/domain.json) | 8 个字段，共 7,488 种组合，全部穷举 |
| [probe.ts](../../../evidence/gate/unit3-ptc/probe.ts) | 真实的 `PtcExecutor`、管线、审批服务、作用域和快照；运行时用脚本化的替身 |
| [../../../lean/properties/gate/unit3-ptc/Unit3.lean](../../../lean/properties/gate/unit3-ptc/Unit3/Proofs.lean) | 模型（`strict` 和 `late` 两个变体）和八条定理 |
| [triage.py](../../../evidence/gate/unit3-ptc/triage.py) | 用一个独立的假设，解释 `strict` 和代码之间的每个差异 |
| [baseline.strict.json](../../../evidence/gate/unit3-ptc/baseline.strict.json) | 已归类的 2,640 个差异 |
| [bugs/](../../../evidence/gate/unit3-ptc/bugs) | 8 个贴近现实的 bug 补丁 |
| [trace.json](../../../evidence/gate/unit3-ptc/trace.json) | 规则对应的文档行和代码行，已 pin |

复现：

```bash
cd lean/properties/gate/unit3-ptc && PATH="$HOME/.elan/bin:$PATH" lake build && cd ..
../../../semantic-modeling-harness/bin/smh check smh.json --report report.strict.json
python3 triage.py report.strict.json
../../../semantic-modeling-harness/bin/smh check smh.json --semantics "../../../lean/properties/gate/unit3-ptc/.lake/build/bin/unit3-semantics late"
```

在仓库根目录用 README 锁定的 smh 重跑生成变异：

```sh
../semantic-modeling-harness/bin/smh mutate evidence/gate/unit3-ptc/smh.json \
  --semantics '../../../lean/properties/gate/unit3-ptc/.lake/build/bin/unit3-semantics late' --sample 2000 --seed 4 \
  --source upstream/packages/core/tool-executor-ptc/src/index.ts:30-37 \
  --source upstream/packages/core/tool-executor-ptc/src/ptc.ts:463-560 \
  --source upstream/packages/core/tool-executor-ptc/src/ptc.ts:640-650 \
  --report evidence/gate/unit3-ptc/mutate.67df033.generated.json
```

## 检查了什么

输入（详见 [RULES.md](../../../spec/gate/unit3-ptc.md)）：

- 直接调用的工具：`run_code`、`echo`，或不存在的 `ghost`；
- 程序依次调用的工具：最多两个，每个取 `echo`、`secret` 或 `ghost`；
- `secret` 是否被 agent 限制掉；
- 策略对 `echo` 和对 `run_code` 的决定；
- 审批的回答；
- 守卫是否拒绝 `echo`；
- 两个子调用之间发生的事：无、限制 `echo`、同名替换 `echo`、取消。

比较的输出：

- 外层调用的结果，以及程序是否运行；
- 每个子调用的状态，以及工具本体是否执行；
- 策略、守卫、审批依次看到的调用；
- `tool/ptc-dispatch-start` 和 `tool/ptc-dispatch` 两种日志。

**唯一的替身是 PTC 运行时**：一个按输入依次调用绑定函数的脚本，和上游 `ptc.spec.ts` 的 `FakeRuntime` 同一个做法，用的是同一个 `PtcRuntime` 服务定义。真正的 Node 运行时会多出子进程和沙箱，这里不测。

| 模型 | 结果 |
|---|---|
| `strict`：注定失败的调用不经过任何监听器 | 2,640 个不一致，`triage.py` 全部解释（见下） |
| `late`：按单元 1 的发现，查不到定义的调用先过策略和守卫 | 7,488 个全部一致 |

`strict` 的差异分类：

| 类别 | 个数 |
|---|---|
| (a) 直接调用不存在的名字，先过策略和守卫 | 2,496 |
| (b) 中途被限制的 `echo` 子调用，先过策略和守卫，问了审批 | 24 |
| (b) 同上，没有问审批 | 48 |
| (b) 中途被同名替换的 `echo` 子调用，先过策略和守卫，问了审批 | 24 |
| (b) 同上，没有问审批 | 48 |

在每一个差异里，执行的工具本体都和 `strict` 一样。差别只在于监听器多看到了一个注定失败的调用。

## 定理

全部已证明，没有 `sorry`：

- `only_run_code_runs_programs`：除了 `run_code`，任何直接调用都不会启动程序，并且一定是错误结果（P1）。
- `strict_direct_not_seen`：在 `strict` 下，直接调用别的工具，策略看不到它（P1）。
- `gate_not_executable`：没有可执行注册的调用，永远不会执行。
- `gate_ran`：一个调用执行了，说明它有可执行的注册，策略没有拒绝，如果策略要求审批则审批通过了，守卫也没有拒绝（P3）。
- `gate_ran_seen`：执行了的调用，策略和守卫都看到过它（P3）。
- `unbound_never_runs`：程序调用没有绑定的工具时，不执行、不记日志、监听器也看不到（P4）。
- `hidden_echo_never_runs`：`echo` 被中途限制或替换后，程序再调用它不会执行（P5）。
- `aborted_never_runs`：取消之后，子调用不执行、不记日志（P7）。

## 检查能不能发现错误

**手写的 bug 补丁**（smh `67df033`，对照 `late` 模型，穷举 7,488 个用例）：8 个里杀死 7 个。

| 补丁 | 结果 |
|---|---|
| 执行器的拒绝不区分子调用（子调用也被当成直接调用拒绝） | 杀死 |
| 执行器不再拒绝直接调用 | 杀死 |
| 子调用跳过策略和审批 | 杀死 |
| 子调用跳过守卫 | 杀死 |
| SDK 按全局视角生成，忽略 agent 的限制 | 杀死 |
| 子调用不带 `parent` | 杀死 |
| 子调用不带步骤快照，改读实时视图 | 杀死（见下） |
| 绑定函数不检查“程序已结束” | **存活** |

“不带步骤快照”这个补丁第一轮存活了：中途加的限制，在实时视图里同样生效，所以看不出差别。真正的差别在同名替换：快照会拒绝替换上来的注册，实时视图会执行它。把“同名替换”加进输入空间后，这个补丁被杀死。

“不检查程序已结束”存活，是因为后面还有一道检查：调度器在启动排队的调用前，会再检查运行信号（`ptc.ts` 第 412 行），取消后直接放弃这个调用。两道检查是冗余防御，去掉任意一道，可观察的行为都不变。

这也回答了单元 1 留下的问题：经 `ctx.tools.execute()` 或 PTC 子调用进入时，入口处已经取消的调用会被上游拦截。普通调用仍会执行 `prepare` 的取消条件检查。

**生成的变异体**（smh `67df033`，对照 `late` 模型，每个变异体使用种子 4 抽样的 2,000 个用例）：范围是 `index.ts` 的 30–37 行，`ptc.ts` 的 463–560 行和 640–650 行。29 个变异体中有 2 个仅改变 TypeScript 类型（第 490、491 行），编译产物相同，计为等价。其余 27 个检出 15 个，存活 12 个。存活的有 9 个被用例运行到，3 个未运行到。

被检出的 15 个（10 个结果不一致，5 个让 probe 崩溃），都落在和本单元有关的行上：

- `index.ts` 第 33、34 行：`run_code` 的查找，以及执行器拒绝条件的三个变体；
- `ptc.ts` 第 486 行：子调用是否带上步骤快照；
- 第 505–508 行：子调用结果怎样交还给程序，以及无 agent 时不写日志；
- 第 530–560 行：结束日志的字段、排队状态、`prepare` 之后是否分派；
- 第 646、649 行：SDK 用哪个视角生成，以及绑定是否建立。

**第 649 行的 `enumerable: true → false` 变异体存活，且有用例运行到这一行。** 桩运行时用 `functions[name]` 直接读取绑定，属性是否可枚举对这种读取没有影响，因此比较结果相同。真实的 Node PTC 运行时用 `Object.keys(binding.functions)` 生成暴露给程序的绑定名，属性可枚举性会影响该列表。同一行的另一个变异体删除了整个绑定注册，被 215 个抽样用例检出。 [Node PTC 运行时](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/src/worker.ts#L142)

存活的 12 个按实际观察归类如下：

| 行 | 内容 | 为什么存活 |
|---|---|---|
| `ptc.ts` 466（3 个） | 识别 `read_image` / `cua` 这两个图片工具 | 输入空间里没有图片工具 |
| `ptc.ts` 468 | 删除绑定入口取消检查抛出的异常 | 用例触发了这条检查，调度器仍会放弃已取消的调用，比较结果相同 |
| `ptc.ts` 472、474、475 | 子调用次数上限 | 用例会检查上限。程序最多调用 2 次，达不到约 2,048 次的上限 |
| `ptc.ts` 535 | 跟踪日志写入任务，好让外层调用等日志写完再结束 | 删掉后日志仍会写入，只是可能晚于外层结果；probe 在批处理结束后读日志，看不出时序差别 |
| `ptc.ts` 544 | 放弃排队中的调用 | 只有并发调用排队时才会走到；程序按顺序调用 |
| `ptc.ts` 647 | `createRunCodeTool` 注册的程序工具的 SDK | 用例到达第 646 行的条件表达式，执行的是注册表分支 |
| `ptc.ts` 649 | 改变绑定属性的 `enumerable` 标记 | 有用例执行绑定注册，桩运行时按名称读取绑定，结果相同 |
| `index.ts` 30 | SDK 提示词段落的 `interpolate` 选项 | 只影响提示词，不影响执行 |

## 没有覆盖的

- **真正的 Node 运行时**：子进程、沙箱、超时、输出限制。这里只有脚本化的替身。
- **并发子调用**：程序按顺序调用，没有测并行调用和排队。
- **子调用次数上限**（`maxSubCallsPerMinute`）、`reset`、沙箱提权审批。
- **子调用的参数改写**：单元 4 的发现在 PTC 下大概率同样成立。`tool/ptc-dispatch` 记录的是另一份解析出来的参数，扩展点如果改写了执行时的参数，日志会对不上。这里没有测。
- **`createRunCodeTool` 注册的程序工具**：它用私有的工具列表，不走注册表的可见性。
- **`when` 条件激活**：子调用对条件注册的处理。
