# 附带检查：准备和执行之间注册表变了

被测对象：`deepseek-ai/deepseek-harness` 提交 `2e39e70`。管线在准备时（`createExecution`）和执行时（`dispatch`）各查一次工具定义。问题是：两次查找之间注册表变了，执行的会不会是另一个定义？

## 结论

- **模型发起的调用是安全的。** AgentLoop 给每个批次都带上步骤快照（`agent.ts` 第 596 行，`toolSet: decision.toolSet`）。在策略、守卫或包装层期间替换、遮蔽或注销工具，调用都会以 `UNKNOWN_TOOL` 失败，不会执行别的定义。这和文档一致。
- **不带快照的程序化调用会执行新定义。** 策略和守卫放行的是 v1，如果在它们之后、执行之前，有人同名替换（或在 agent 作用域遮蔽）了这个工具，执行的就是 v2。文档没有对这种调用做出承诺（快照的保证只针对 `toolSet`），所以记为观察，不算违反规则。上游目前不带快照调用 `ctx.tools.execute()` 的，只有实验性的 `cua-mcp`。
- **本体开始后再改注册表，不影响已经开始的调用**：结果由真正执行的那个定义渲染。
- 第一项“不存在的工具会先走审批”，已经由单元 1（Q1）和单元 3 覆盖，这里不重复。

## 怎么检查的

| 字段 | 取值 |
|---|---|
| `withToolSet` | 是否带 `ctx.tools.resolve()` 的步骤快照 |
| `change` | `none`；`replace`（注销 v1，在全局注册同名 v2）；`shadow`（在 agent 作用域注册 v2）；`remove`（注销 v1） |
| `when` | 在哪个阶段改：策略监听器、守卫、包装层、工具本体内部 |

一共 32 种组合，全部穷举，用真实的 native 执行器和管线。文档有规定的格子写成 judge（[../../../lean/properties/gate/side-lookup/Side.lean](../../../lean/properties/gate/side-lookup/Side/Proofs.lean)，带一条定理 `judge_none_iff`）：

- **S1**：什么都不改时，v1 执行并渲染。
- **S2**：带快照时，执行前的替换、遮蔽、注销会让调用失败（`docs/subsystems/tools.md` 第 182 行；`packages/core/tools/README.md` 第 71 行）。
- **S3**：注销且没有替换时，不能执行。
- **S4**：成功结果由真正执行的定义渲染（`get` 的 JSDoc）。
- **S5**：已经开始的本体，不会被注册表的变化打断。

不带快照、执行前被替换或遮蔽的 6 个格子不加约束，只记录观察结果。

**结果**：judge 接受未变异实现的全部 32 个答案。用 smh `67df033` 重跑单元 2 的补丁 `bug-snapshot-by-name`（快照只比名字），有 6 个答案被 judge 拒绝。

## 观察表

| 带快照 | 改动 | 在策略、守卫、包装层期间改 | 在本体里改 |
|---|---|---|---|
| 是 | 替换 / 遮蔽 / 注销 | `UNKNOWN_TOOL`，不执行 | v1 执行并渲染 |
| 否 | 替换 / 遮蔽 | **v2 执行并渲染** | v1 执行并渲染 |
| 否 | 注销 | `UNKNOWN_TOOL`，不执行 | v1 执行并渲染 |
| 任意 | 不改 | v1 执行并渲染 | v1 执行并渲染 |

复现：

```bash
cd lean/properties/gate/side-lookup && PATH="$HOME/.elan/bin:$PATH" lake build && cd ..
../../../semantic-modeling-harness/bin/smh check smh.json --report report.json
```
