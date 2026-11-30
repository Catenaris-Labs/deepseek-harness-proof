# findings

我们写下的规格中，在真实实现上不成立的 10 处。每处一个文件夹，内容包括现象、触发条件、证据、模型定理、修复和复核意见。总体说明见 [`summary.md`](../summary.md) 第二部分，每处对应的性质见 [`docs/PROPERTIES.md`](../docs/PROPERTIES.md)。这些结论都没有报告给上游。

| # | 应当成立的性质 | 严重度 | 状态 |
| --- | --- | --- | --- |
| [1](01-duplicate-batch-ids/README.md) | 同一批工具调用的日志总能读回 | 高 | 已修复：[1bcf574](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/1bcf5741ba0fd42fc59a00ccf6f670df4ed31b1c) |
| [2](02-claimed-prompt-lost-on-crash/README.md) | 已受理的消息在崩溃恢复后仍会交付 | 中 | 已修复：[b785391](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/b7853914bc6649b5482f13c3ed0e908acbf95271) |
| [3](03-unstarted-card-header/README.md) | 冷加载后，未启动的工具卡保留工具名和参数 | 中低 | 已修复：[d2edc18](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/d2edc1866c2ba782bd4c21f76f1c9bc17629e5e6) |
| [4](04-reused-id-merges-cards/README.md) | 每次调用对应一张独立的工具卡 | 中低 | 已修复：[2a290bb](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/2a290bbcf84f7da916f085361f4e6241ff1c3a21) |
| [5](05-plugin-rewrites-identity/README.md) | 实际执行、日志与观察者看到的是同一个调用 | 低 | 已修复：[ef64b7d](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/ef64b7d0713a0c0f9c364b8251e287a6e9991d51) |
| [6](06-pending-approval-undecided/README.md) | 崩溃时待定的审批会得到决定 | 低 | 已修复：[cd0b1a4](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/cd0b1a47e4230d26e5d999bc41cf991f1c313d43) |
| [7](07-stale-version-link/README.md) | 版本链接只返回该版本的内容 | 低 | 已修复：[975a622](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/975a622b103bc39a740877c6625ccc3b69fe6ab6) |
| [8](08-steer-split-loses-prompt/README.md) | 在任意崩溃前缀下，插话之后的消息仍在某个队列中 | 中低 | 已修复：[d0834c3](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/d0834c3688644628698092d6e9947474def2b369) |
| [9](09-unsettled-job-registration/README.md) | 每个任务登记都有对应的结算记录 | 低 | 已修复：[1ce6a92](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/1ce6a92bf1ce1197c97e2dca75173b0ca0658ed9) |
| [10](10-cancel-drops-claimed-prompt/README.md) | 普通 Web 停止保留已领取、未写入历史的输入 | 中 | 已修复：[46d0c6f](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/46d0c6f9885ae50dee780fb3d1be5d637bd0afa0) |
