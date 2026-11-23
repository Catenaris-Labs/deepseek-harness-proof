# 单元 3：代码模式（PTC）下的工具调用

被测单元：挂载 `PtcExecutor` 后，一个模型调用走真实的 `ctx.tools.execute()`。如果它是 `run_code`，程序在运行时里执行，通过绑定函数发起子调用。上游提交 `2e39e70`。

## 出处

- **[NOTE]** `.agents/notes/implemented/feature/2026-06-15-ptc.md`（PTC 决策笔记）：第 37、41、49、51、87 行
- **[README]** `packages/core/tool-executor-ptc/README.md`：第 12、77 行
- **[PROMPT]** `PtcExecutor` 给模型的指令（`index.ts` 第 14 行）：“`run_code` is the only tool you can call directly — a tool call naming any other tool fails”
- **[SUB]** `docs/subsystems/tools.md`：第 182 行（步骤快照对 PTC 子调用同样适用）、第 400 行（子调用日志）
- 单元 1 的 R1–R8（策略、审批、守卫）在这里原样适用于每个调用，包括子调用。

## 规则

**P1　只有 `run_code` 能直接调用。** 直接调用别的工具会失败（`UNKNOWN_TOOL`），不会执行。[PROMPT；README 12]

  - 文档没有说这种失败发生在策略之前还是之后。单元 1 的 Q1 在这里同样存在：代码对“可见但不能直接调用”的工具，在策略之前就拒绝；对根本不存在的工具，先走完策略和守卫才报错。规格的默认变体 `strict` 要求两者都不经过策略；变体 `late` 按单元 1 的发现，让不存在的工具先过策略。

**P2　`run_code` 自己走完整的管线。** 策略能在程序运行前看到并拒绝它：“a permission plugin can inspect the program text before it runs”。[NOTE 49]

**P3　每个子调用都走完整的管线。** 子调用有自己的执行身份，依次经过 `tools/pre-execute` 策略、审批、守卫，和直接调用完全一样。[NOTE 51：“Every sub-call retains its own immutable execution identity and traverses the full tool pipeline”；NOTE 87：“Nested tools retain their registry policy and approval path”]

**P4　程序只能看到当前 agent 可见的工具。** SDK 和绑定由作用域的可见工具生成；被限制掉的工具、不存在的工具都没有绑定。[README 12：“Scoped restrictions determine the generated SDK”；NOTE 41：SDK “shares lookup and execution visibility”]

**P5　程序运行中途的限制或同名替换立即生效。** 新的限制或同名替换，会阻止还没开始的调用继续使用已经准入的注册，对 PTC 子调用同样适用。所以程序里已经拿到的绑定，在这之后调用会失败，不会执行，也不会改去执行替换上来的那个注册。[SUB 182：“the returned set decides … every call in its batch, including PTC program subcalls … A same-name replacement or a new restriction stops unstarted calls from using an admitted registration”]

  - 失败发生在策略之前还是之后：同 P1，`strict` 要求之前，`late` 允许之后。

**P6　子调用日志。** 每个真正开始的子调用，在策略之前记一条 `tool/ptc-dispatch-start`，结束时记一条 `tool/ptc-dispatch`，带上错误代码。没有绑定、或者因为程序已经结束而没开始的调用，不记日志。[SUB 400：“Before policy, each actually started sub-dispatch records only pairing ids, name, and normalized arguments”]

**P7　取消。** 外层调用被取消后，程序里之后的子调用不会开始；运行时报告 `abort` 时，`run_code` 返回 `ABORTED`。[README 77；NOTE 52：“The run-scoped signal connects outer settlement to execution cancellation”]

## 输入

- `direct`：模型直接调用的工具，`run_code`、`echo` 或 `ghost`（没有注册）。
- `program`：程序依次调用的工具，最多两个，每个取 `echo`、`secret`、`ghost`。程序会捕获每个调用的错误，然后继续。
- `secretHidden`：agent 是否用 `restrict({deny: ['secret']})` 限制掉 `secret`。
- `preEcho`：策略对 `echo` 的决定，`next`、`deny` 或 `ask`。
- `preRunCode`：策略对 `run_code` 的决定，`next` 或 `deny`。
- `approval`：审批服务的回答，`allowed-once` 或 `rejected`。
- `guardEcho`：一个守卫是否拒绝 `echo`。
- `midway`：在第一个子调用结束、第二个开始之前发生的事：`none`；`hideEcho`（agent 限制掉 `echo`）；`shadowEcho`（agent 在自己的作用域注册另一个 `echo`，即同名替换）；`abort`（外层调用被取消）。

`echo` 和 `secret` 都注册在全局。调用带着 `ctx.tools.resolve()` 给出的步骤快照，和 AgentLoop 一样。

## 输出

- `isError`、`code`：外层调用的结果。
- `programRan`：运行时是否被调用。
- `subs`：每个程序调用的结果：`status` 取 `unbound`（没有绑定）、`ok` 或 `error`；`ran` 表示工具本体是否执行。
- `policySaw`、`guardSaw`、`asked`：策略、守卫、审批依次看到的调用名，子调用后面加 `*`。
- `starts`：`tool/ptc-dispatch-start` 记录的名字；`settles`：`tool/ptc-dispatch` 记录的名字和错误代码。

## 替身

运行时是一个按 `program` 依次调用绑定函数的替身，和上游 `ptc.spec.ts` 里的 `FakeRuntime` 同一个做法（同一个 `PtcRuntime` 服务定义）。它不含任何关卡逻辑：没有绑定就记 `unbound`；调用抛错就记 `error`；结束时如果运行信号已取消，就报告 `abort`，否则正常返回。
