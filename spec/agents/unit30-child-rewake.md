# 单元 30 · 取消后唤醒同一子会话并复用调用 ID

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。范围是 Web 停止一个本地子 agent（spawn 或 fork）的运行中工具，再从同一浏览器子会话唤醒它；两轮使用同一工具名，复用或不复用调用 ID。唤醒分两个时点：旧工具体仍在排空时，或父会话已收到旧激活的 aborted 通知后。[历史报告](../../docs/history/agents/unit30-child-rewake.md) · [问题 #4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4)

- **W1 取消后的返回值不生效。** 停止只针对子会话本身。旧工具体在停止后返回的值不进入子会话日志、子模型输入、父通知或页面；旧轮的结果为 `ABORTED`，以 aborted 结束。[工具取消](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/README.md#use-this-package) · [消息与中断](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#messaging-interrupting-and-discovering)
- **W2 唤醒开启新轮。** 浏览器消息只寻址子会话：运行中的子 agent 收到新输入，已释放的子 agent 冷恢复。新工具在旧工具退出、旧轮结束之后才启动，使用新的执行 token；排空时唤醒沿用同一个 agent 对象，释放后唤醒得到新对象。[消息与中断](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#messaging-interrupting-and-discovering)
- **W3 父会话的通知与激活一一对应。** 每个结算的激活向父会话发一条完成通知，携带停止原因和该激活的输出。排空时唤醒只有一次激活，最终发一条 completed，带新值；释放后唤醒先有一条 aborted、不带工具值，再有一条 completed、只带新值。[启用委派](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/subagent/subagent/README.md#enabling-delegation)
- **W4 每轮的调用各自成卡。** 子会话的 Web 聊天为每轮的调用显示一张卡，归属该轮和该调用 ID：旧轮为取消错误，新轮为成功并只显示新值。实时页面与整页刷新后相同。[会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly) · [单元 31 I3](unit31-same-turn-calls.md)

组件比较驱动真实 Web Host 和 Chrome，在停止、唤醒、新工具启动和完成时读取父子两份持久化日志，并读取实时与刷新后的工具卡。原版在复用调用 ID 的 4 例中把两轮合成一张卡，违反 W4（问题 #4）。
