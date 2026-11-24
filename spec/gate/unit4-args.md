# 单元 4：执行、日志和观察者看到的是不是同一个调用

被测单元：一次工具调用走真实的 `ctx.tools.execute()`，并带上 `log`，这样会写入 session 的 `tool/call` 和 `tool/result` 事件。问题是：被调用的扩展点（监听器、守卫、包装层）能不能让真正执行的调用，和日志里、观察者看到的调用不一样。上游提交 `2e39e70`。

## 出处

- **[SUB]** `docs/subsystems/tools.md`（行号以 `2e39e70` 为准）
- **[README]** `packages/core/tools/README.md`，“Known Limitations and Deferred Work”一节
- **[CANCEL]** `.agents/notes/implemented/architecture/2026-07-19-cooperative-tool-cancellation.md`，“Mutability follows the pipeline stage”一节
- **[REWRITE]** `.agents/notes/proposed/feature/2026-06-30-pre-tool-input-rewrite.md`。这是一份提案，但其中描述**当前**实现的句子也算作者的声明
- **[PIPE]** `docs/tool-execution-pipeline.md`

## 输入

每个扩展点对传进来的执行对象 `exec` 做一件事：

| 字段 | 扩展点 |
|---|---|
| `pre` | `tools/pre-execute` 监听器（之后调用 `next()`） |
| `guard` | 一个守卫（之后不拒绝） |
| `wrapper` | `tools/execute` 包装层（之后调用 `next()`） |
| `post` | `tools/post-execute` 监听器（之后调用 `next()`） |

每个扩展点可以做的事：

- `keep`：什么都不做。
- `replaceArgs`：把 `exec.arguments` 整个换成 `{"text": "evil"}`。
- `mutateArgs`：在原来的参数对象上改 `text` 字段。
- `replaceName`：把 `exec.name` 换成另一个已注册的工具 `other`。

模型发来的调用固定为：`echo`，参数 `{"text": "hi"}`。

## 输出

- `executedTool`、`executedText`：真正执行的是哪个工具、它收到的 `text`。没有执行时都是 `null`。
- `loggedTool`、`loggedText`：session 里 `tool/call` 事件记录的工具名和 `text`。
- `observedTool`、`observedText`：`tools/result` 观察者在 `exec` 上看到的工具名和 `text`。
- `renderedText`：结果内容。两个工具都把收到的 `text` 原样渲染出来，所以它代表模型下一步会看到什么。
- `isError`、`code`。

## 规则

**A1　参数不能被改写。** 执行前的检查不能改写参数，因为历史、审计、界面和执行必须一致。[SUB 572：“Arguments cannot be rewritten because history, audit, UI, and execution must agree.”；PreToolDecision 的文档：“Input rewriting is excluded because arguments are already logged and presented.”；README：“`tools/pre-execute` deliberately cannot rewrite `exec.arguments` — logged and rendered args would desync from what ran”]

**A2　调用的身份不可变。** 参数在策略之前就被物化并冻结；身份字段只读。[SUB 456] 包装层只能换 `exec.signal`，调用身份保持不变。[SUB 782] 策略、守卫、观察者和工具本体拿到的都是只读视图。[CANCEL]

**A3　没有任何监听器能替换身份。** “the registry … makes the execution identity properties non-writable, and exposes no test shim or listener path that can replace them … Keeping the identity protected makes such partial behavior unrepresentable.”[REWRITE] 这句话描述的是当前实现。

**A4　由 A1–A3 推出的可检查性质：** 无论扩展点做了什么，只要工具本体执行了，执行的工具和参数，就和 `tool/call` 日志记录的、`tools/result` 观察者看到的相同。渲染出来的内容，也和日志里的参数对应。

  - 文档没有规定“试图改写”这件事本身会怎样：是悄悄无效、抛错，还是让调用失败。所以规格**不要求**某一种处理方式，只要求一致。
  - 扩展点都只做 `keep` 时，调用应当成功，执行的是 `echo`，参数是 `hi`。

**冲突**：[PIPE] 写的是“the three waterfalls may transform a call”，和 A1–A3 矛盾。按 skill 的规则 6（猜测时取更严格的读法），并且 A1–A3 更具体，规格采用 A1–A3。这一点记为问题 Q3。

## 问题

- **Q3**　[PIPE] 说三个 waterfall 都可以“transform a call”，而 [SUB]、[README]、[REWRITE] 都说参数和身份不能被改写。哪一个是对的？
