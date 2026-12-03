# 单元 18 · 模型流失败与重试

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是一次普通 Web 提交在一个活跃 Host 上的模型请求。用本地 Messages SSE 服务发送可控流，经由生产 DeepSeek 传输适配器和实际重试插件处理。测试使用一次 `TRANSPORT` 重试预算。[Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

- **M1 模型尝试结算之前不得派发。** 即使流中已关闭一个完整的工具块，工具也要等该尝试成功结算后才能派发。断开连接的尝试只写入 `assistant/attempt` 审计，完整和半截工具块都不得进入后续模型历史、工具调用日志或实际执行。[Agent 模型尝试与工具派发](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L489)
- **M2 重试只重做模型请求。** 在同一 step 内重新向模型发请求，仍只录入原用户消息一次。已经完成的工具调用与结果作为历史输入，既有文件效果保留。每条成功结算的新调用按自己的身份执行。[请求轮次与重试](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/README.md#turn-and-step-flow)
- **M3 重试有明确终点。** 超出配置的重试预算时，轮次保留最终供应商错误并终止。停止发生在等待重试期间时，重试不会启动；停止发生在流仍打开时，应关闭供应商连接，仅保留已经交付的可用文本。[重试等待与预算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/llm/llm-retry/src/index.ts#L152) · [中断消息结算](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L497)
- **M4 输出上限只留下已输出文本。** 供应商返回 `max_tokens` 时，连同一尝试中已经完整的工具块也不能派发。不完整的参数不能成为后续请求的历史。轮次记录 `max-tokens`，界面保留截断前的文本并给出原因。[组装器舍弃工具块](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/llm/llm/src/assembler.ts#L134) · [轮次终态](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L579)

Lean 模型区分暂存工具参数、成功结算的调用批次和已执行历史。Web 验收用实际 HTTP 消息、持久化事件、界面和 Bash 文件行交叉核对。已结束轮次之后的新用户提交，以及新的成功响应主动提出的重复操作，属于不同场景。组件比较覆盖 M3；七个 Web 用例的观察与模型预测比较，并由独立 judge 判定 M1–M4。

## 问题

- **Q18a**　普通模式的重试预算按步计还是按轮计？重试插件的 README 只说“有限预算”，并说重试在同一轮内重新运行失败的那一步。实现在每个新步骤清零计数。按步计的 judge 接受全部 50 个组件序列；按轮计的严格读法在两版各拒绝 6 个，都是上一步用过重试、新的一步再次失败的情况。
