# 单元 1 报告：单次工具调用的放行

被测对象：`deepseek-ai/deepseek-harness` 提交 `2e39e70`。一次工具调用走真实的 `ctx.tools.execute()`，依次经过原生执行器、`executeToolBatch` 和 `ToolExecutionPipeline`。

## 结论先说

1. **按“未知工具在分派时才报错”的读法（`late`），真实代码和 Lean 模型在全部 21,000 种输入上完全一致。** 模型上证明的定理都成立，没有 `sorry`。
2. **不存在的工具会先走完策略、审批和守卫，才报 `UNKNOWN_TOOL`。** 这是问题 Q1，需要团队确认。按严格读法（`strict`，未知工具在任何策略之前就被拒绝），有 8,820 个用例不同，全部属于这一类：
   - 600 个用例里，审批答复者被问到了，也就是用户会被要求批准一个根本不存在的工具；
   - 3,360 个用例里，守卫被调用了；
   - 4,860 个用例里，结果是策略拒绝、审批拒绝或取消，而不是 `UNKNOWN_TOOL`。

   文档没有规定这一点。代码注释写的是“unknown tools retain dispatch-stage handling”，说明这是作者有意为之，所以不算 bug，而是待确认的设计问题。
3. **检查本身有效。**
   - 故意改错模型的一条规则（批准后跳过守卫），检查会报出 224 个差异。
   - 8 个手写的现实 bug 抓住了 7 个，没抓住的那个从这个入口不可达。
   - 自动生成的变异体，每个存活的都已逐个归类，见下文。

## 文件

| 文件 | 内容 |
|---|---|
| [RULES.md](../../../spec/gate/unit1-gate.md) | 规则 R1–R8，每条注明文档出处；问题 Q1、Q2 |
| [domain.json](../../../evidence/gate/unit1-gate/domain.json) | 输入域：7 个字段，共 21,000 种组合，全部穷举 |
| [probe.ts](../../../evidence/gate/unit1-gate/probe.ts) | 调用真实代码；所有外部因素都换成由输入决定的桩 |
| [../../../lean/properties/gate/unit1-gate/Unit1.lean](../../../lean/properties/gate/unit1-gate/Unit1/Proofs.lean) | 模型和定理；`strict`、`late` 两种读法 |
| [smh.json](../../../evidence/gate/unit1-gate/smh.json) | 默认使用 `strict` 模型；`--semantics "../../../lean/properties/gate/unit1-gate/.lake/build/bin/unit1-semantics late"` 切换到 `late` |
| [triage.py](../../../evidence/gate/unit1-gate/triage.py) | 逐条归类 `strict` 报告里的反例 |
| [baseline.strict.json](../../../evidence/gate/unit1-gate/baseline.strict.json) | 已归类的 8,820 个差异，作为 baseline |
| [trace.json](../../../evidence/gate/unit1-gate/trace.json) | 模型定义到上游源码和文档行号的对应，已 pin |
| [bugs/](../../../evidence/gate/unit1-gate/bugs) | 8 个手写 bug 补丁 |

复现：

```bash
cd lean/properties/gate/unit1-gate && PATH="$HOME/.elan/bin:$PATH" lake build && cd ..
../../../semantic-modeling-harness/bin/smh check smh.json --baseline baseline.strict.json
../../../semantic-modeling-harness/bin/smh check smh.json --semantics "../../../lean/properties/gate/unit1-gate/.lake/build/bin/unit1-semantics late"
python3 triage.py baseline.strict.json
```

## 检查覆盖了什么

- **方式**：穷举，共 21,000 个用例，不是抽样。
- **输入**：
  - 工具是否已注册；
  - pre-execute 的五种返回；
  - 审批服务是否挂载，以及答复者的四种答复；
  - 是否带 agent；
  - 0 到 3 个守卫；
  - 七种取消时刻；
  - 包装层是否调用 `next()`。
- **比较的字段**：`runs`、`asked`、`guardsCalled`、`isError`、`code`、`name`、`deniedBy`。
- **真实运行的代码**：`ToolRuntime`、原生执行器、`executeToolBatch`、`ToolExecutionPipeline`、`ApprovalService`。
- **换成桩的部分**：pre-execute 监听器、审批答复者、守卫、`tools/execute` 包装层和工具本体。每个桩都只按输入返回固定的结果。

## 定理（`../../../lean/properties/gate/unit1-gate/Unit1.lean`，全部已证明）

| 定理 | 内容 |
|---|---|
| `runs_iff` | 本体执行的充要条件。其余关于 `runs` 的定理都由它推出 |
| `deny_is_final`、`cancel_is_final` | pre-execute 返回 deny 或 cancel 时，本体不执行 |
| `guard_denial_is_final` | 只要有一个守卫拒绝，本体就不执行 |
| `guards_only_narrow` | 多加一个守卫，不会让原本不执行的调用变成执行 |
| `guard_order_irrelevant` | 守卫的顺序不影响本体是否执行 |
| `ask_needs_grant` | ask 之后本体执行，蕴含答复是 `allowed-once` 并且调用带 agent |
| `no_channel_denies` | ask 时如果没有审批服务，本体不执行 |
| `entry_abort_skips_everything` | 调用前就已取消时，什么都不做，结果是 `ABORTED_BEFORE_DISPATCH` |
| `unknown_never_runs` | 不存在的工具，本体永远不执行 |
| `strict_unknown_not_asked` | 严格读法下，不存在的工具不会被询问审批（只对 `strict` 成立） |
| `ran_then_ok_or_aborted` | 本体执行了，结果要么成功，要么是 `ABORTED` |
| `guards_called_le` | 守卫的调用次数不超过守卫个数 |

除 `strict_unknown_not_asked` 外，这些定理对 `strict` 和 `late` 都成立。因为 `late` 和代码在全部用例上一致，在这 21,000 种输入的范围内，这些性质对真实代码也成立。

## 反例归类

`triage.py` 把 `strict` 报告里的 8,820 个差异全部归为 Q1，没有未解释的差异。

归类的方法：每个差异的输入都是 `ghost`，并且 `late` 模型的输出和真实代码完全相同。

## 检查能不能发现错误

**故意改错模型**：`unit1-semantics broken` 让批准后的调用跳过守卫，检查报出 224 个差异，最小的是 ask + allowed-once + 守卫 `[true]`。

**手写 bug**（`bugs/`，用 smh `67df033` 对照 `late` 模型，穷举 21,000 个用例，检出 7/8 个）：

| 补丁 | 结果 | 能暴露它的最小输入 |
|---|---|---|
| bug-approved-skips-guards：人工批准后跳过守卫 | 抓住 | ask + allowed-once + 守卫 `[true]` |
| bug-ask-ignores-agent：没有 agent 的 ask 也去问审批 | 抓住 | ask + 没有 agent |
| bug-only-two-guards：只看前两个守卫 | 抓住 | 守卫 `[false, false, true]` |
| bug-last-guard-wins：报告最后一个拒绝的守卫 | 抓住 | 守卫 `[true, true]` |
| bug-cancellation-beats-denial：取消压过拒绝 | 抓住 | ask + 没有审批服务 + 在 pre 时取消 |
| bug-no-recheck-before-dispatch：守卫之后不再检查取消 | 抓住 | ghost + 在 pre 时取消 + 包装层不调用 `next()` |
| bug-wrapper-masks-unknown：包装层的结果掩盖了未知工具 | 抓住 | ghost + 包装层不调用 `next()` |
| bug-no-entry-abort-check：prepare 里不检查“调用前已取消” | **存活** | — |

存活的补丁移除了 `prepare` 开头针对已取消调用的提前返回。可达性探针确认普通调用会执行第 195 行的条件检查。对入口处已经取消的调用，`batch.ts` 的 `runGroup` 在第 131 行就用 `signal.aborted` 把批次标成 aborted，之后不再调用 `prepare`，所以用例没有进入这条提前返回分支。PTC 子调用的路径见单元 3。

**生成变异体**：范围是 `pipeline.ts` 的 117–345 行和 453–494 行，以及 `index.ts` 的 393–401 行。第一轮共 59 个，杀死 30 个。

第一轮存活的变异体里，有两个改的是 `bodyInvoked`。它们暴露了一个真缺口：输入域里没有“本体已完成、包装层还拿着结果时被取消”这种情况。规则 R8c 是覆盖这种情况的，所以给 `abort` 加了 `after` 这个取值，用例数从 18,000 变成 21,000。

补上之后，对 263–345 行重跑，19 个里杀死 10 个。`bodyInvoked` 的两个和第 329 行的一个，现在都被杀死了。

用 smh `67df033` 按相同的完整行范围和更新后的 21,000 个用例重跑，60 个生成变异体中检出 33 个，存活 27 个。存活的有 20 个被用例运行到、4 个未运行到、3 个的可达性无法自动判定。263–345 行的专项重跑仍检出 10/19 个。

存活项的原因如下。可达性探针有时只能确认到达变异所在的整条语句，表中的原因还结合了代码和输入域：

| 行 | 变异 | 归类 |
|---|---|---|
| 128（2 个）、139、277 | 和 `source.reject`、`parent` 有关 | 原生执行器没有 `reject`，这里的调用也没有 `parent`，所以在这个入口上等价。放到单元 3 的 PTC 去查 |
| 138、140 | `toolSet`、`schema` | 不在输入域里（条件工具不在范围内） |
| 142、145、318（2 个） | `deferContext`、`concludeTurn` | 桩本体不用这些功能，属于范围外 |
| 152（2 个）、160、161、180 | `finalizeContent`、`projectContent` | 桩工具没有定义这两个回调，属于范围外 |
| 156 | 删除拒绝不可序列化参数的异常 | 输入域没有这类参数 |
| 272、290 | 删除 `fused.dispose()` | 只是监听器没有清理，在比较的字段上看不出来（属于资源泄漏这一类） |
| 275、291 | 删除对 `exec.signal` 的赋值 | 包装层没有替换信号，所以本体拿到的信号是同一个。要测这个，需要包装层替换信号，属于范围外 |
| 286、343 | 本体或包装层抛出异常时的分类 | 输入域里没有抛异常的情况，已在“没有覆盖的”里列出 |
| 474、475 | 把 `reason`、`displayReason` 传给审批 | 桩策略不带 reason，答复者也不检查。属于审批请求的字段，不是放行规则 |
| 479、482、490 | `approvalCancelled` 改为 `true` | 只在“调用方已取消、审批答复却不是 cancelled”时有区别。真实的审批服务在调用方取消时总是返回 `cancelled`，所以从这个入口不可达（同 Q2） |

存活的变异体里，没有一个改变了“本体执不执行”。凡是会影响放行的变异体，全部被杀死了。

## 没有覆盖的

- `tools/post-execute`、`projectContent`、`finalizeContent`，以及 `tools/result` 观察者。
- 一个批次里的多个调用、并行调度。
- agent 作用域上的守卫：这里只注册了全局守卫。
- `toolSet`（条件工具）。
- 包装层或本体抛出异常、参数校验失败的情况。
- 包装层替换信号的情况。
- PTC 执行器，留给单元 3。
- **Q2 在这个入口上观察不到。** 审批期间一旦取消，审批服务总是返回 `cancelled`，所以不会出现“已取消、审批结果却是拒绝”的组合。
