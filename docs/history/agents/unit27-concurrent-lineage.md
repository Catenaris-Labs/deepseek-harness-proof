# 单元 27 · 多 agent 并发与 PTC 调用层级

本次历史实测使用 `2e39e70` 加仓库的 `evidence/baseline/fixes.series`。四条真实 Chrome 用例分别走普通工具、标准 PTC、显式组合到第三层和第四层。两条并发会话的四份正常轨迹均获 Lean 接受，八份故意错配的轨迹均被拒绝。[Lean 规格与定理](../../../lean/properties/agents/unit27-concurrent-lineage/Unit27/Proofs.lean) · [Web 用例](../../../evidence/agents/unit27-concurrent-lineage/concurrent-lineage.e2e.ts)

## 同一个调用 ID 如何区分

每条用例在同一个 Web Host 上打开两个独立的 Chrome 页面。每页建立自己的工作区、会话和 agent。脚本模型在两个会话中都给根调用分配 `unit27-shared`，对应 PTC 路径上的子调用 ID 也逐层相同。两个探针分别返回 `RESULT_ALPHA` 和 `RESULT_BRAVO`。

A 进入叶子工具体后保持等待，再提交 B。在两个工具体都已进入、都还没返回时放行 B。等待 B 的 Chrome 页面显示自己的最终回复，并确认 A 仍未向模型交付结果，再放行 A。两条会话日志各留下一套调用、子调用和结果。测试逐项核对了守卫看到的 agent、工具集、执行 token 和父 token，以及工具体、模型、浏览器和持久化记录的归属。同一条路径上的工具集引用相同，两个 agent 的工具集引用不同。

| Web 用例 | 实际调用路径 | 观测到的结果 |
| --- | --- | --- |
| 普通工具 | `probe_leaf` | 两个会话复用根调用 ID，分别收到各自的标记。 |
| 标准 PTC | `run_code → probe_leaf` | 两边的子调用 ID 也相同。子调用的开始与结束记录都指向本会话的根。程序在运行时确认 SDK 中没有 `tools.run_code`。 |
| 显式组合 | `run_code → outer_program → inner_program → probe_leaf` | 两个具名程序通过上游公开工厂创建。每个程序只绑定下一层工具。三条边逐层核对，嵌套结果从叶子向根返回，每层在本会话落盘。 |
| 四层组合 | `run_code → outer_program → middle_program → inner_program → probe_leaf` | 两个并发会话使用相同根 ID，逐层核对父 token、直接父 ID 和根 ID，叶子按反序完成。 |

## PTC 能嵌套几层

以模型直接调用的 `run_code` 为第 0 层。标准 PTC 从该步骤已准入的工具生成程序 SDK，注册表保留 `run_code` 名称。因而标准程序不能通过 `tools.run_code` 递归调用自身。直接使用叶子工具的用例到第 1 层。显式配置具名程序工具后，本轮真实 Node 测到了第 4 层。[工具注册表](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/index.ts) · [程序工具工厂](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/src/run-code.ts) · [绑定与子调用记录](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/src/ptc.ts)

下表以三层用例为例，`R` 代表两边复用的根 ID。测试分别读取两份真实会话日志。根事件使用原生调用和结果记录，只存调用 ID。其余各层的开始和结束事件都显式存储直接父 ID 和根 ID。

| 深度 | 调用 | 调用 ID | 直接父调用 ID | 根调用 ID |
| --- | --- | --- | --- | --- |
| 0 | run_code | R | 无 | R（按根语义） |
| 1 | outer_program | R:ptc:1 | R | R |
| 2 | inner_program | R:ptc:1:ptc:1 | R:ptc:1 | R |
| 3 | probe_leaf | R:ptc:1:ptc:1:ptc:1 | R:ptc:1:ptc:1 | R |

Lean 对任意有限的已配置调用链证明每条边指向直接父节点、所有后代继承最初的根；还证明按会话读取交错的结果时，另一个会话的结果不可见，即使两个根 ID 完全相同。四种模式都把 B 的落盘结果配给 A。两种具名组合还分别篡改叶子的直接父和根。判定器拒绝全部八份错配观测。

这里的深度由实际可见的程序工具及其私有绑定决定。最深的真实用例验证了四条边，尚未测量部署可承受的最大深度、不同资源或超时配置、保留状态的运行时重入，以及同一父 agent 派生的子 agent。建模的归属以 hook 遵守接口契约为前提。

运行 `./unit27-concurrent-lineage/run.sh --reporter verbose`。程序工具工厂通过上游 Web 测试环境的 `requireBuilt` 加载，与 Host 使用同一份运行时值类型。调试时混用 Vitest 源码工厂与构建产物会导致结构化返回值解码失败，统一加载后完整调用链通过。
