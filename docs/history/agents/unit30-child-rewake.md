# 单元 30 · 取消后唤醒同一子会话并复用调用 ID

基于 `2e39e70` 的本地 Web 构建，含单元 21、23、25 补丁。应用本单元补丁前，四条复用 ID 的 Chrome 轨迹中，旧工具在收到取消信号后仍实际返回 `OLD_LATE_VALUE`。新模型输入、子会话持久化日志和父完成通知都没有这个值。但子会话的 Web 聊天工具卡片发生了反方向的错配：新轮的成功值显示在旧轮下。刷新后现象相同。更换新调用 ID 的对照显示两张正确卡片。[Lean 规格](../../../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean) · [Web 测试](../../../evidence/agents/unit30-child-rewake/child-rewake.e2e.ts)

## 两个唤醒时点

Chrome 通过父会话产生一个有名字的子 agent，在子会话的旧工具体运行时点击 **Stop generating**。工具体先观察实际 abort 信号，再在测试放行后返回旧值。测试从同一浏览器子会话再次发送消息，核对唤醒回执使用原子会话 ID。两轮使用同一工具名和调用 ID，持久化结果分别按轮号读取。

| 唤醒时点 | 新轮何时开始 | 执行实例 | 父会话实际收到的通知 |
| --- | --- | --- | --- |
| 取消已受理，旧工具体仍被测试暂停 | 唤醒请求获受理时旧工具还没有返回。旧工具返回、旧轮落下 aborted 终态之后，新工具才启动。 | 同一运行中 agent 对象，两个独立的执行 token | 同一次激活最终发出一条 completed，携带新值 |
| 父模型已收到旧激活的 aborted 通知 | 旧实例已释放，从原子会话恢复，启动新轮 | 同一持久化会话，新 agent 对象和执行 token | 先收到一条 aborted，无工具值；然后一条 completed，只带新值 |

本地 spawn 和带已完成父历史的 fork 都覆盖了以上两个时点。两种时点的旧轮均有且仅有一条 `ABORTED` 工具结果，新轮均有且仅有一条成功结果 `NEW_GOOD_VALUE`。旧轮的取消审计可以作为历史保留。测试单独读取唤醒消息之后的模型输入，核对新调用 ID 和成功正文，并直接核对父模型实际看到的发送者、通知原因、正文及顺序。

## 修复前的浏览器卡片

| 同一子会话的两轮 | 持久化结果 | Chrome 聊天卡片（实时与刷新后） |
| --- | --- | --- |
| 复用 ID，4 例 | 旧轮取消，新轮成功 | 只有一张，挂在旧轮，状态为成功，展开后是新值 |
| 新轮换用独立 ID，1 例 | 旧轮取消，新轮成功 | 旧轮一张错误卡片，新轮一张成功卡片，展开新卡可见新值 |

测试展开实际卡片，读取其所属轮号、调用 ID、状态和正文。客户端聊天工具节点的匹配函数对开始和结果都只取调用 ID，缺少轮次。这与跨轮复用时只剩一张卡片的观测一致。[上游聊天工具节点](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-chat/src/client/conversation-nodes/tool.ts#L304)

## 证明与复核

原有 5 条 Lean 定理覆盖执行生命周期。正在停止的工具体即使返回成功值也只会结算为取消；停止尚未收敛时新调用不能启动；旧轮结束后可以在新轮复用 ID；带旧轮号的返回不改变新轮状态或父通知。定理使用含会话、轮次和调用 ID 的规格模型。真实 Host 在放行新工具前已经等待旧工具退出。运行时未注入一个生产路径上无法自然到达的跨轮回调。

新增两条 Lean 定理。`distinct_turns_keep_both_cards` 证明对任意已有卡片表，依次写入两个不同轮次的结果后，以各自的键查询都会得到自己的状态和正文。`reused_call_renders_cancel_then_success` 把同一会话、同一调用 ID 的旧轮取消和新轮成功具体化，对任意递增轮号和任意成功值，按调用顺序读取都会得到两张卡片。判定器从子会话日志的两条结果生成预期卡片，再分别比较 Chrome 实时和刷新后读出的完整卡片列表。[Lean 模型与定理](../../../lean/properties/agents/unit30-child-rewake/Unit30/Proofs.lean)

## 修复后

聊天工具节点在每个会话内按轮号和原始调用 ID 组装。流式参数、工具开始和结果归入同一轮的卡片。嵌套 PTC 事件沿用所在轮次。分页若从嵌套调用中途开始，客户端等到能确定轮次后再组装。[修复补丁](../../../evidence/agents/unit30-child-rewake/fix-web-tool-card-turn.diff)

| Chrome 场景 | 用例数 | 实时与整页刷新后的观测 |
| --- | ---: | --- |
| spawn 和 fork，各在旧工具退出前或旧激活释放后唤醒，复用调用 ID | 4 | 每例恰有两张卡。旧轮为 `error`，展开可读到 `tool call aborted`。新轮为 `ok`，只出现新值 `NEW_GOOD_VALUE`。 |
| spawn，旧工具退出前唤醒，新轮使用独立调用 ID | 1 | 同样显示旧轮取消、新轮成功，两张卡保留各自的调用 ID。 |

5 条严格 Chrome 回归全部通过，共比较 10 份页面观测。每例另做 6 次反向检查，分别改坏持久化结果归属、新模型输入、父通知、实时卡片、刷新卡片或旧卡的取消说明，Lean 判定器拒绝全部 30 份。聊天、会话组装和工具 UI 的 2,555 项客户端测试通过，含嵌套工具复用 ID 的分页回放。原有长会话 Chrome 用例也通过了分页后的卡片定位、顺序和独立展开检查。

从尚未应用本单元补丁的检出复核。构建和浏览器依赖见根目录复现说明。

```sh
git -C upstream apply fix-web-tool-card-turn.diff
(cd upstream && pnpm run build:artifacts)
./unit30-child-rewake/run.sh --reporter verbose
```

在修复前的 Web 构建上，`DSH_UNIT30_EXPECT_CARD_MERGE=1 ./unit30-child-rewake/run.sh --reporter verbose` 用于确认四条复用轨迹出现已知合并，同时要求独立 ID 对照符合规格。

本次 Chrome 结论限于标准 Web 聊天视图、本地普通工具、受控模型和在线父会话。其他视图、同一轮内重复 ID、Host 重启和外部子 agent 后端均未纳入这组测试。
