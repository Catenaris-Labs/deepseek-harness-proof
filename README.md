# DeepSeek Harness 工具调用验证

本项目验证 DeepSeek Harness 在提交 `2e39e70496aa02986ca6a820c5d497e816b69d7e` 上的工具调用规则。Lean 定理描述模型的性质，semantic-modeling-harness（smh）把同一批输入交给模型和真实 TypeScript 代码，并比较可观测结果。

[技术报告](docs/REPORT.md) · [项目计划与环境记录](docs/PLAN.md)

## 仓库结构

| 目录 | 内容 |
|---|---|
| [docs/](docs/) | 总报告与项目计划 |
| [unit1-gate/](unit1-gate/REPORT.md) | 单次调用的策略、审批、守卫与取消 |
| [unit2-visibility/](unit2-visibility/REPORT.md) | 工具作用域、继承、限制与步骤快照 |
| [unit3-ptc/](unit3-ptc/REPORT.md) | 代码模式下的直接调用与工具子调用 |
| [unit4-args/](unit4-args/REPORT.md) | 实际执行、会话日志与结果观察者的一致性 |
| [side-lookup/](side-lookup/REPORT.md) | 注册表在调用准备和执行之间发生变化时的行为 |
| [smh-lean/](smh-lean/) | 各实验共享的 Lean 协议实现 |

各单元目录内的 `lean/`、`probe.ts`、`domain*.json` 和 `smh.json` 构成实验入口。`RULES.md` 和 `trace.json` 记录规则及其来源，`REPORT.md` 记录结果与复现命令。已归类的 `baseline*.json` 随仓库保留，原始检查报告和变异运行日志由本地命令生成。

## 复现

需要 Git、Node.js 24.9 或更新版本、Python 3 和可运行 `lake` 的 Lean 环境。各 Lean 工程均固定在 Lean 4.36.0。

在本仓库根目录准备依赖：

```sh
git clone https://github.com/deepseek-ai/deepseek-harness.git upstream
git -C upstream checkout --detach 2e39e70496aa02986ca6a820c5d497e816b69d7e
(cd upstream && npx -y pnpm@11.28.5 install --frozen-lockfile)

git clone https://github.com/Lizn-zn/semantic-modeling-harness.git ../semantic-modeling-harness
git -C ../semantic-modeling-harness checkout --detach ebb170b16cb37734a30a2284c59d412857c6ad43
```

例如，从仓库根目录运行单次调用放行的穷举检查：

```sh
(
  cd unit1-gate &&
  (cd lean && lake build) &&
  ../../semantic-modeling-harness/bin/smh check smh.json \
    --semantics 'lean/.lake/build/bin/unit1-semantics late' \
    --report report.late.json
)
```

其余实验的命令和预期结果见上表链接的各单元报告。
