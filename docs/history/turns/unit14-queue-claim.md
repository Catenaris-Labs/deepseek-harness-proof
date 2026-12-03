# 单元 14 · Web 队列领取和插话

上游 `2e39e70`（`0.2.2-rc.5`）在 macOS Chrome 的六种受控交错全部通过。成功移除的消息执行零次，其余保留的消息各执行一次。两条后续消息在所有场景中都按 FIFO 顺序各执行一次。[规格](../../../spec/turns/unit14-queue-claim.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

| 队列操作 | 操作先于领取 | 领取先于操作 |
|---|---|---|
| 编辑 | Web 收到受理。相同消息 ID 在下一轮使用编辑后的内容执行一次。 | Web 收到 `session/queue-item-not-found`，原文在下一轮执行一次。 |
| 移除 | Web 收到受理。目标消息没有被领取、接纳或执行。 | Web 收到 `session/queue-item-not-found`，已领原文在下一轮执行一次。 |
| 插话 | Web 收到受理。相同消息 ID 转到 `next-step`，原文在当前轮执行一次。 | Web 收到 `session/queue-item-not-found`，原文在下一轮执行一次。 |

每个用例从真实 Web 输入框提交一个正在运行的任务和三条排队消息，再从队列界面发出 `session/updateQueue`。测试控制这条真实 HTTP 请求的放行时机。领取先行时，Agent 已发出真实的 `agent/inbox/claimed` 并从待领列表撤下该消息。测试在 `agent/pre-step` 等待点让操作抵达原始 Host，此时该消息还没有写入 `user/message`。操作先行时，运行中的任务暂停在模型响应，待队列变更完成后继续。[浏览器用例](../../../evidence/turns/unit14-queue-claim/queue-claim.e2e.ts)

验收比较 RPC 回执、领取事件及消息 ID、落盘的 `user/message` 与轮次、实际送入模型的新增消息、Native Bash 在临时工作区写出的文件行和浏览器里的最终回复。测试结束时真实队列和 Web 队列列表均已清空。模型提供确定性的响应和工具决定，Web、Host、会话持久化和 Bash 使用原始 TypeScript 运行路径。

## Lean 与复现

13 条定理通过 `lake build`。模型证明了领取和移除分别是吸收状态，成功编辑后在轮次边界领取的是新内容，成功插话后在步骤边界领取的是同一份原内容，以及单条消息在任意建模动作序列下至多被领一次。六个真实 Web 用例把观察值交给从该模型构建的判定器。判定器额外拒绝了错误受理迟到操作、重复接纳、重复文件写入、错误轮次、后续输入顺序颠倒、缺少可见结果六项人工篡改。[Lean 模型](../../../lean/properties/turns/unit14-queue-claim/Unit14/Proofs.lean)

结果限于单个活跃 Web Host、普通文本队列，以及一次队列操作与领取之间的两种顺序。Host 崩溃或重启、断线与多窗口，以及领取后被取消或被插件拒绝的结果需要独立验证。

按根目录说明准备上游检出、依赖和 Lean 后运行。

```sh
(cd upstream && pnpm run build:artifacts)
./unit14-queue-claim/run.sh --reporter verbose
```

macOS 默认使用已安装的 Chrome，其他环境默认使用 Playwright Chromium。可通过 `DSH_QUEUE_CLAIM_CHROMIUM` 指定浏览器。测试会清理暂存用例和临时工作区。
