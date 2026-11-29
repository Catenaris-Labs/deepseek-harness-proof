# findings

我们写下的规格中，在真实实现上不成立的 10 处。每处一个文件夹，内容包括现象、触发条件、证据、模型定理、候选修复和复核意见。总体说明见 [`summary.md`](../summary.md) 第二部分，每处对应的性质见 [`docs/PROPERTIES.md`](../docs/PROPERTIES.md)。这些结论都没有报告给上游。

| # | 应当成立的性质 | 严重度 | 状态 |
| --- | --- | --- | --- |
| [1](01-duplicate-batch-ids/README.md) | 同一批工具调用的日志总能读回 | 高 | 有补丁 |
| [2](02-claimed-prompt-lost-on-crash/README.md) | 已受理的消息在崩溃恢复后仍会交付 | 中 | 有补丁 |
| [3](03-unstarted-card-header/README.md) | 冷加载后，未启动的工具卡保留工具名和参数 | 中低 | 有补丁 |
| [4](04-reused-id-merges-cards/README.md) | 每次调用对应一张独立的工具卡 | 中低 | 有补丁 |
| [5](05-plugin-rewrites-identity/README.md) | 实际执行、日志与观察者看到的是同一个调用 | 低 | 有补丁，不在修复版基线中 |
| [6](06-pending-approval-undecided/README.md) | 崩溃时待定的审批会得到决定 | 低 | 有补丁 |
| [7](07-stale-version-link/README.md) | 版本链接只返回该版本的内容 | 低 | 有补丁 |
| [8](08-steer-split-loses-prompt/README.md) | 在任意崩溃前缀下，插话之后的消息仍在某个队列中 | 中低 | 两版均可复现 |
| [9](09-unsettled-job-registration/README.md) | 每个任务登记都有对应的结算记录 | 低 | 两版均可复现 |
| [10](10-cancel-drops-claimed-prompt/README.md) | 普通 Web 停止保留已领取、未写入历史的输入 | 中 | Web 停止已入基线；显式丢弃的持久化另行待审 |
