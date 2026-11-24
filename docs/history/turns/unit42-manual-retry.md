# 单元 42 · 供应商故障、停止与手动重试

使用真实 Web Host、DeepSeek Messages 适配器和本地受控 HTTP 服务。将自动重试预算设为零，以便从独立的模型请求数和日志来源区分手动续跑。每个用例只提交一次原始任务。[真实 Host 用例](../../../evidence/turns/unit42-manual-retry/manual-retry.e2e.ts)

| 首次尝试 | 原轮终态 | 调用空输入手动重试接口 |
| --- | --- | --- |
| 收到 HTTP 响应头后，服务保持连接且一直不发送正文 | 配置的 350 毫秒空闲期限到达，原轮以 TIMEOUT 结束 | 进入新轮并成功 |
| 服务已收到请求，用户先停止，服务随后尝试返回 HTTP 503 | aborted，供应商连接关闭 | 请求未被受理 |
| HTTP 503 已结算，再调用停止 | 原轮仍是 SERVER | 进入新轮并成功 |

在两条获准续跑的轨迹里，以同一 requestId 重发空输入均未触发第三次供应商请求。日志有一条原用户输入和一条来源为 retry 的空控制消息，重试标识对应实际请求；成功后再提交新的空请求会被拒绝。5 条 Lean 定理和 3 条实测轨迹通过，另有 12 次反向判定被拒绝。[定理与判定器](../../../lean/properties/turns/unit42-manual-retry/Unit42/Proofs.lean)

这里控制的是停止与故障的两侧确定顺序。覆盖一条生产适配器和可重复的服务端行为。真实商用端点的可用性与延迟另计。复跑原项目 4 个套件的 74 条测试均通过，包括按失败请求的供应商选择策略、换供应商时重置步骤预算、传输卡住和退避期间取消。外部工具收到取消后继续工作的情形单独验证。

运行 `./unit42-manual-retry/run.sh --reporter verbose`。原项目套件分别为 `llm-retry/tests/{transport-recovery,retry}.spec.ts` 和 `session-controller/tests/{empty-prompt,continuation}.host.spec.ts`。

另对生产 pi-ai OpenAI Responses 路由运行上游单例 `adapter.spec.ts -t "forces one wire request for an SDK-retryable provider failure"`。本机服务返回带重试提示的 429，适配器以错误结束，服务端只收到一次 `/v1/responses`。该测试观察单次适配器调用内部的 HTTP 请求数。Host 的整轮重试预算与用户手动续跑由上文的其他测试覆盖。
