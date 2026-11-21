# 单元 1：单次工具调用的放行规则

被测单元：一次工具调用经过 `ctx.tools.execute()`（原生执行器 → `executeToolBatch` → `ToolExecutionPipeline` 的 prepare / dispatch / complete），从调用方给出调用到拿到最终结果。上游提交 `2e39e70`。

## 出处缩写

- **[PIPE]** `docs/tool-execution-pipeline.md`
- **[SUB]** `docs/subsystems/tools.md`（行号以 `2e39e70` 为准）
- **[README]** `packages/core/tools/README.md`
- **[CANCEL]** `.agents/notes/implemented/architecture/2026-07-19-cooperative-tool-cancellation.md`
- **[APPROVAL]** `packages/interaction/user-approval/src/index.ts` 中 `request()` 的 JSDoc。这是作者在代码里写的说明，不是外部规范。
- **[CODE]** 只从代码读出、文档没写的行为。按 skill 的要求，这类规则只记录，标为“待确认”，不当作规格。

## 输入（外部因素）

| 字段 | 含义 |
|---|---|
| `tool` | `echo`：已注册的工具；`ghost`：没有注册的名字 |
| `pre` | 唯一的 `tools/pre-execute` 监听器的返回：`next`（交给默认值）、`allow`、`deny`、`cancel`、`ask` |
| `approval` | `null`：没有挂载审批服务；否则是审批服务挂载后，唯一的答复者返回的结果 |
| `hasAgent` | 调用是否带 agent |
| `guards` | 按注册顺序排列的守卫；`true` 表示该守卫拒绝 |
| `abort` | 调用方在哪个时刻取消：`none`、`entry`（调用前就已取消）、`pre`（在 pre-execute 监听器里）、`approval`（在答复者里）、`wrapper`（在 `tools/execute` 包装层调用 `next()` 之前）、`body`（在工具本体里，本体随后正常返回）、`after`（包装层拿到结果之后、返回之前） |
| `wrapper` | 唯一的 `tools/execute` 包装层：`next`（调用 `next()`）、`short`（不调用 `next()`，自己返回一个成功结果） |

只有执行到对应阶段时，取消才会发生。比如 `abort = approval` 而审批没被询问，就等于没有取消。

## 输出（比较的字段）

- `runs`：工具本体是否被调用。
- `asked`：审批答复者是否被调用。
- `guardsCalled`：被调用的守卫个数。
- `isError`、`code`、`name`：结果是否出错，以及 `error.info` 的 `code` 和 `name`（没有则为 `null`）。
- `deniedBy`：如果是守卫拒绝，给出第几个守卫（从 0 开始）；否则为 `null`。

## 规则

**R1　默认放行。** pre-execute 监听器调用 `next()` 时，结果是 allow。[SUB 831, 572]

**R2　拒绝。** pre-execute 返回 `deny` 时，本体不执行，结果是带拒绝理由和 `info` 的错误。[SUB 545–555, PIPE]

**R3　取消。** pre-execute 返回 `cancel` 时，本体不执行，结果是 `ABORTED_BEFORE_DISPATCH`（`AbortError`），不显示为策略拒绝。[SUB 545–547, CANCEL]

**R4　询问。** pre-execute 返回 `ask` 时，只有审批服务返回 `allowed-once` 才继续往下走。其他情况都变成拒绝，`info.name` 为 `ApprovalError`：[SUB 535, 572, PIPE]
  - R4a　没有挂载审批服务：`APPROVAL_UNAVAILABLE`，不询问。
  - R4b　调用没有 agent：`APPROVAL_UNAVAILABLE`，不询问。[SUB 572；“agent-less request becomes a denial”]
  - R4c　答复为 `rejected`、`cancelled`、`unavailable` 时，对应 `APPROVAL_REJECTED`、`APPROVAL_CANCELLED`、`APPROVAL_UNAVAILABLE`。

**R5　守卫。** 只有在决定为 allow 之后（包括 R4 批准之后）才检查守卫。[PIPE 图：pre → allow → guards；approval → allowed-once → guards；SUB 745]
  - R5a　守卫按顺序调用，第一个拒绝的守卫决定结果，后面的守卫不再调用。[SUB 747：“returns the first denial”]
  - R5b　守卫拒绝时本体不执行。没有给 `info` 的守卫拒绝，结果的 `info` 为空。[SUB 535]
  - R5c　决定不是 allow 时，不调用任何守卫。

**R6　执行。** 通过 R1–R5 之后进入 `tools/execute` 包装层。包装层调用 `next()` 才会执行本体；不调用 `next()` 时，包装层自己的结果就是最终结果。[README：“`tools/execute` wraps dispatch”；SUB 782]

**R7　未知工具。** 没有注册的工具名，最终结果是 `UNKNOWN_TOOL`（`ToolNotFoundError`），并且不会结束这一轮。[README, SUB 574]
  - 未知工具会不会先走 pre-execute、审批和守卫？文档没有写。图里把未知工具当作“registered tool body”之前的一步。[CODE] 代码注释是“unknown tools retain dispatch-stage handling”，即在分派阶段才报错。这里按严格的读法：**未知工具不应该被询问审批**，记为问题 Q1。
  - 包装层不调用 `next()` 时，未知工具也不会被包装层的成功结果掩盖。[CODE，待确认]

**R8　取消的分类。** [CANCEL]
  - R8a　调用前就已取消（`entry`）：跳过 pre-execute、审批、包装层和本体，结果是 `ABORTED_BEFORE_DISPATCH`。
  - R8b　取消导致本体没有执行，包括在 pre-execute 或审批期间取消、在包装层中取消：结果是 `ABORTED_BEFORE_DISPATCH`。
  - R8c　本体已执行后才取消，并且本体成功：结果是 `ABORTED`。
  - R8d　拒绝（策略、审批、守卫）比一般的取消更具体，取消时保留拒绝结果。
  - R8e　审批服务在请求的信号已取消时返回 `cancelled`，不再询问答复者；询问途中被取消也返回 `cancelled`。[APPROVAL]
  - R8b 和 R8d 有重叠：在审批期间取消、而审批结果是“拒绝”时，按哪条处理？文档没有说清楚。这里认为审批结果为 `cancelled` 时属于取消（R8b），其他拒绝属于拒绝（R8d）。记为问题 Q2。

## 问题

- **Q1**　不存在的工具，是否应该在策略和审批之前就被拒绝？目前的严格读法是：不应该询问审批。
- **Q2**　调用方在审批期间取消、审批结果又是拒绝时，结果应该是哪一个？
