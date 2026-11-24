# 单元 52 · PTC 父程序与子工具的独立审批

Chrome 在临时工作区选中 Read Only。脚本模型发出一条 `run_code`，申请一次 workspace-write。程序只调用一次生产 `write` 工具。这个子调用也明确申请 workspace-write，请求在工作区新建 `consent.txt`。测试从真实审批面板逐项答复，再从磁盘读回会话事件和目标文件。[Chrome 回归](../../../evidence/approval/unit52-ptc-child-consent/child-consent.e2e.ts)

| 父程序审批 | 子工具审批 | 分派记录 | 文件结果 |
| --- | --- | --- | --- |
| 拒绝 | 没有产生请求 | 无子调用 | 文件不存在 |
| 允许一次 | 拒绝 | 一次 write | 文件不存在 |
| 允许一次 | 允许一次 | 一次 write | 内容为 `unit52 consent` |

每次点击答复前文件均不存在。父审批绑定 `u52-root`，子审批绑定 `u52-root:ptc:1`。两者的审批 ID 不同，每条决定都引用对应请求的 ID。子分派记录的父调用和根调用均为 `u52-root`。

3 条 Lean 定理证明该模型只有在父子都获准时才允许写入，并分别给出父授权单独存在和父拒绝时的推论。3 条 Chrome 轨迹均获判定器接受，9 次反向检查覆盖审批绑错、决策前出现文件、最终效果错误。[Lean 模型](../../../lean/properties/approval/unit52-ptc-child-consent/Unit52/Proofs.lean)

运行 `./unit52-ptc-child-consent/run.sh --reporter verbose`。范围是从只读到一次工作区写入的一层嵌套调用，审批通过后由本机文件提供器执行。
