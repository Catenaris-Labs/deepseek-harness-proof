# 单元 31 · 同一轮内复用工具调用 ID

修复前，在基于 `2e39e70`、已应用单元 21、23、25、30 补丁的本地 Web 构建上，两个同名工具调用都执行一次，调用体、结果钩子和受控模型收到的成功或失败值均与输入对应。复用 `callId` 的三条轨迹中，Chrome 均只显示第二个结果。同一个模型步骤里重复声明 ID 还会产生标准读取器拒读的会话日志。[Chrome 测试](../../../evidence/agents/unit31-same-turn-calls/same-turn-calls.e2e.ts) · [Lean 规格](../../../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean)

## 修复前的六条 Chrome 轨迹

每例只从浏览器提交一条用户消息。受控模型请求 `unit31_probe(ARG_ALPHA)` 和 `unit31_probe(ARG_BETA)`，前者返回 `RESULT_ALPHA`，后者抛出错误 `RESULT_BETA`。同批场景等两个工具体都进入后，依次放行，核实实际完成顺序。跨步骤场景等模型看到第一条成功结果后才发第二次调用。每例都核对原始 v4 文件中的事件，并单独通过正式会话读取接口打开日志。

| 调用安排 | ID | 模型最后收到的结果与原始审计归属 | 标准日志读取 | Chrome 实时与刷新后 |
| --- | --- | --- | --- | --- |
| 同批，A 先结束 | 独立 | A 成功，B 失败 | 成功 | 两张正确卡片 |
| 同批，A 先结束 | 相同 | A 成功，B 失败 | 拒读，重复声明 ID | 一张错误卡，工具名字段为空，仅有 B 的标记 |
| 同批，B 先结束 | 独立 | A 成功，B 失败 | 成功 | 两张正确卡片 |
| 同批，B 先结束 | 相同 | A 成功，B 失败 | 拒读，重复声明 ID | 一张错误卡，工具名字段为空，仅有 B 的标记 |
| 同轮，A、B 分两步执行 | 独立 | A 成功，B 失败 | 成功 | 两张正确卡片 |
| 同轮，A、B 分两步执行 | 相同 | A 成功，B 失败 | 成功 | 一张错误卡，保留工具名，仅有 B 的标记 |

**审计归属。** 两个工具体收到不同的执行 token。测试按 token 和参数核对 `tools/result`，再核对实际写入的两条 `tool/call` 与两条 `tool/result`。每条结果的 `sourceEventSeqs` 恰好指向自己的调用序号。反向完成时，模型仍按声明顺序收到 A 成功、B 失败。两个结果的原始 ID 相同，只凭该字段无法区分来源。测试同时使用参数、错误状态、正文标记和源事件序号来区分它们。

**日志可读性。** 同批重复 ID 时，工具已经执行，原始压缩 JSONL 也有两条来源正确的结果。标准读取器在校验更早的 `assistant/message` 时抛出 `SessionPersistenceCorruptionError`，原因为 `assistant/message repeats advertised tool call unit31-first`。跨步骤复用时，第一条结果已经结算，第二次声明相同 ID 可以通过读取校验。Chrome 刷新使用仍在运行的 Host，测试单独检查磁盘读取。没有重启 Host。

**卡片归属。** 单元 30 的聊天卡片键在会话内取轮号和调用 ID。同轮复用时两次调用得到完全相同的键。六例各展开卡片两次，分别在实时页面和整页刷新后读取显示状态、工具名、原始 ID 和正文标记。错误摘要和展开正文可以显示同一个错误，因此正文按每张卡出现的不同结果标记核对，卡片数量按 DOM 行核对。

## 修复前的 Lean 证明与判定

五条定理覆盖三个性质。

- 在一个会话内，两条调用的起始事件序号各不相同。沿各自结果中的源事件边可以找回正确调用，按结果渲染会分别得到两张卡。该性质允许两个原始 ID 相等。
- 若两次调用的轮号和 ID 都相同，但起始序号不同，任何仅接收轮号和 ID 的单值查询函数都无法同时返回两次调用各自的序号。
- 在 v4 未结算 ID 的模型中，第一次声明尚未结算就再次声明必被拒绝。相同 ID 在结算后可以再次声明并结算。这两条定理只刻画本次涉及的格式规则。

观测模式逐层核对真实输出和已知差异，每例另做五次反向检查，分别改坏源事件边、模型结果顺序、标准读取结论、实时卡片数和刷新后顺序。严格模式要求已执行的调用能从正式接口读回，并且实时与刷新后的两张卡都与各自审计结果一致。

```sh
DSH_UNIT31_BASELINE=1 ./unit31-same-turn-calls/run.sh --reporter verbose
DSH_UNIT31_BASELINE=1 DSH_UNIT31_STRICT=1 ./unit31-same-turn-calls/run.sh --reporter verbose
```

实测观测模式 6/6 通过，30 份反向观测全部被 Lean 拒绝。严格模式 3/6 通过。三个独立 ID 对照全部通过，两条同批重复在标准读取断言处失败，分步复用在实时卡片断言处失败。观测模式独立核对了三个重复用例在刷新后的卡片差异。

范围为标准 Web 聊天、原生本地测试工具、受控模型适配器和 JSONL 后端。实测没有向外部模型服务发送请求，也没有覆盖 PTC、其他存储后端或 Host 冷恢复。

## 单元 31 修复与回归

Host 在接受模型的完整回复后先检查这一个批次的所有工具调用 ID。出现重复时，保存一条含原始模型流的 `assistant/attempt` 供审计，以 `INVALID_RESPONSE` 结束轮次。此路径写入的工具调用、工具结果和对模型可见的 `assistant/message` 均为零。直接调用 `ctx.tools.execute()` 也会在选择执行器之前校验整个批次。[Host 补丁](../../../evidence/agents/unit31-same-turn-calls/fix-duplicate-tool-batch.diff)

聊天界面在会话内按轮号、步骤号和原始调用 ID 归集卡片。模型在后续步骤复用 ID 时，旧卡保留自己的参数和结果，新卡使用新步骤的参数和结果。嵌套 PTC 的投影沿用所在步骤，客户端测试同时覆盖了从嵌套事件中间开始加载的历史页。[Web 补丁](../../../evidence/agents/unit31-same-turn-calls/fix-web-tool-card-step.diff)

新增 4 条 Lean 定理，单元共 9 条。批次有重复时，规格中的待分派列表为空，原来可回放的历史仍然可回放。ID 各异时，分派顺序等于模型声明顺序。对于不同步骤的两次调用，只要两条结果分别携带所属调用的轮号、步骤号和 ID，按步骤组装并读取就会得到两张各自携带正确结果的卡片。这个结论允许轮号和 ID 完全相同。[Lean 证明](../../../lean/properties/agents/unit31-same-turn-calls/Unit31/Proofs.lean)

| 修复后的真实 Chrome 用例 | 数量 | 结果 |
| --- | ---: | --- |
| 同批声明 `A,A`、`A,B,A`、`B,A,A` | 3 | 三种排列均整批拒绝。预执行钩子、工具体、结果钩子均未进入。正式接口可读回一次失败尝试、原始重复 ID 和错误终态。实时与刷新后均显示轮次失败。 |
| 同轮分两步复用 ID | 1 | 两张卡均保留原 ID。第一张展开为 `ARG_ALPHA`、成功、`RESULT_ALPHA`，第二张为 `ARG_BETA`、失败、`RESULT_BETA`。整页刷新后逐卡核对一致。 |
| 独立 ID，同批正序、反序完成或分两步执行 | 3 | 工具执行、模型输入、审计来源和两张卡片均符合规格。 |

单元 31 严格回归 7/7 通过，单元 30 跨轮 Chrome 回归 5/5 通过，另有一条长会话 Chrome 分页回归和 3,335 项相关包测试通过。两份补丁已在临时目录从 `2e39e70` 加单元 30 补丁重建，应用后的文件与实测源码逐字节一致。此前已经写坏的会话日志未做迁移。本次回归使用新生成的会话。

以下命令用于已应用单元 30 补丁的检出。

```sh
git -C upstream apply fix-duplicate-tool-batch.diff
git -C upstream apply fix-web-tool-card-step.diff
(cd upstream && pnpm run build:artifacts)
./unit31-same-turn-calls/run.sh --reporter verbose
```
