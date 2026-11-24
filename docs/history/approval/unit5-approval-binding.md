# 单元 5 · 审批绑定与取消

在 DeepSeek Harness `2e39e70` 上，**576 个用例全部与 Lean 模型一致**。在这些受控交错里，没有观察到批准串到另一调用、迟到答复恢复已取消调用、或审批审计配对错误。

## 用例和结果

输入域穷举三种调用身份配置、两种请求先后顺序、每次调用各四种动作计划，以及六种保持各调用内部动作顺序的交错。每个用例先让两个调用都进入待审批状态，再记录初始快照和每个动作后的快照。

| 维度 | 覆盖 |
|---|---|
| 调用身份 | 同会话不同调用 ID、不同会话不同调用 ID、不同会话相同调用 ID，各 192 个用例 |
| 单次调用动作 | 批准后取消、拒绝后取消、取消后迟到批准、取消后迟到拒绝 |
| 检查字段 | SDK 请求中的会话、调用 ID、工具名；审批日志的询问和决定配对；工具结果；工具本体实际收到的会话、调用 ID 与参数标记 |
| 差分结果 | 576 个用例，0 个差异，0 个拒绝 |

例如，在不同会话中给两个调用分配相同的 `call-a`。先取消会话 B 的调用，再送达它的迟到批准，同时会话 A 继续等待。此时没有工具执行，B 只有一条 `cancelled` 决议。之后批准 A，只有 A 的参数标记出现在执行记录中，B 的结果仍为 `ABORTED_BEFORE_DISPATCH`。

## 实现和证据范围

[Lean 模型](../../../lean/properties/approval/unit5-approval-binding/Unit5/Proofs.lean)使用按调用索引的状态。七个定理证明了事件不影响另一调用、终态在后续序列中保持不变、没有自己的批准就不会进入已批准状态，以及执行记录要求对应调用已批准等性质。证明覆盖模型中任意长度的动作序列；TypeScript 的比对限于上表的有限输入域。[规则与边界](../../../spec/approval/unit5-approval-binding.md)

[TypeScript probe](../../../evidence/approval/unit5-approval-binding/probe.ts)经过实际的原生工具执行器、审批服务、SDK 审批桥接及双向 JSON-RPC。SDK 客户端的人工答复由测试提供，工具本体只记录调用。probe 在服务端输入流看到迟到的响应帧之后再采样，避免把「测试没有送达答复」误算为成功。每一步都等待本次调用结算后再继续。结果不覆盖答复已到达但尚未分派时的取消竞争、Web 审批通道或崩溃恢复。

## 复现

使用根目录 README 里的固定版本依赖和 Lean 4.36.0。从仓库根目录运行：

```sh
(
  cd evidence/approval/unit5-approval-binding &&
  (cd lean && lake build) &&
  ../../../semantic-modeling-harness/bin/smh check smh.json --report report.json
)
../semantic-modeling-harness/bin/smh trace check evidence/approval/unit5-approval-binding/trace.json --root upstream
```

初次检查用 smh 提交 `ebb170b`。原始 JSON 报告可在本地重新生成。
