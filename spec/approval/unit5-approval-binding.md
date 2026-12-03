# 单元 5 · 审批绑定与取消

被测版本为 DeepSeek Harness `2e39e70496aa02986ca6a820c5d497e816b69d7e`。这是[第二版跟踪 issue](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)的第一项。

## 规格

- **A1 单次批准。** 只有对应调用自己的 `allowed-once` 才能放行。两个调用可以同名；不同会话可以使用相同的工具调用 ID，二者仍是不同请求。用参数标记区分真正执行的调用。出处：[审批结果和请求身份](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/approval.md)与 [SDK 审批桥接](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/sdk/server/src/server.ts#L127-L143)。
- **A2 取消是终态。** 取消先完成时，调用不执行，已撤回请求的迟到答复不产生第二次决议或工具执行。反过来，工具已经完成后取消，不会改变此前的决议。出处：[审批请求的 signal 约定](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/approval.md#approval-request)。
- **A3 审计配对。** 每次询问在正确会话写入一条 `approval/asked`，并按审批 ID 写入一条对应的 `approval/decided`。并发时允许不同审批的日志交错。出处：[审批分派和审计](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/approval.md#dispatch-and-audit)。

## 实验边界

两个同名工具调用都先进入等待状态；每次先执行一个可控动作，并等到该调用完成后才继续。动作包括给出批准或拒绝，或者取消调用。每次取消先完成的用例都会通过真实 JSON-RPC 送达原请求的迟到答复。每步观察审批结果、工具结果和工具本体记录。测试覆盖两个独立的原生工具批次在同一进程内重叠，包含同会话和跨会话。Web 审批界面、跨进程崩溃恢复、授权持久化、批准刚到但工具尚未分派时的竞争，以及两个操作同时发生的其他微任务交错均超出此实验。
