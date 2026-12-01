# 单元 42 · 供应商故障、停止与手动重试

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是一次普通 Web 提交的模型请求失败或被停止后，用空输入请求手动续跑。[历史报告](../../docs/history/turns/unit42-manual-retry.md)

- **M1 失败的请求可以续跑。** 本轮已受理用户输入（或一条空的重试消息），且最后一个请求步骤的尝试以失败结算，轮次以模型请求错误结束时，该轮可以用空输入续跑。[续跑资格](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/continuation.ts#L26)
- **M2 停止或完成的轮次不可续跑。** 用户停止或正常完成的轮次没有续跑资格；系统消息不算已受理的输入；之后的新轮次开始时，旧轮的资格作废。[续跑资格](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/continuation.ts#L26) · [空输入提交](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L326)
- **M3 续跑是新的一轮。** 受理的续跑开启新轮次，只把空的重试消息记入日志，不重复原用户输入。[空输入提交](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L326)

组件比较对日志前缀折叠续跑资格投影，覆盖 M1、M2。M3 和真实 HTTP 故障由 Web Host 用例观察，与模型预测比较，并由独立 judge 判定 M1–M3。

## 问题

- **Q42a**　哪些模型请求错误允许手动续跑？代码固定为 `RATE_LIMIT`、`SERVER`、`TIMEOUT`、`TRANSPORT`、`EMPTY_RESPONSE`、`STREAM_CLOSED` 六种，注释称这是固定的产品策略，但文档没有列出。独立 judge 对错误码不作限定，只检查其余条件。
