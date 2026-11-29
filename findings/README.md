# findings

我们写下的规格中，在真实实现上不成立的 10 处。每处一个文件夹，内容包括现象、触发条件、证据、模型定理、修复和复核意见。总体说明见 [`summary.md`](../summary.md) 第二部分，每处对应的性质见 [`docs/PROPERTIES.md`](../docs/PROPERTIES.md)。这些结论都没有报告给上游。

| # | 应当成立的性质 | 严重度 | 状态 |
| --- | --- | --- | --- |
| [1](01-duplicate-batch-ids/README.md) | 同一批工具调用的日志总能读回 | 高 | 已修复：[a34306f](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/a34306f06a019e4101deef4c62883018623cb306) |
| [2](02-claimed-prompt-lost-on-crash/README.md) | 已受理的消息在崩溃恢复后仍会交付 | 中 | 已修复：[99d6096](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/99d6096296fa5d260cf40c228831bdcb05afa192) |
| [3](03-unstarted-card-header/README.md) | 冷加载后，未启动的工具卡保留工具名和参数 | 中低 | 已修复：[89db7c4](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/89db7c42e112f13dabb156528786b424719599b7) |
| [4](04-reused-id-merges-cards/README.md) | 每次调用对应一张独立的工具卡 | 中低 | 已修复：[3b2b085](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/3b2b0851cce6a126015fc813c803188cec1fb06e) |
| [5](05-plugin-rewrites-identity/README.md) | 实际执行、日志与观察者看到的是同一个调用 | 低 | 已修复：[d707ac0](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/d707ac0e9a00b7f4f90edd5971917f59e1f4de05) |
| [6](06-pending-approval-undecided/README.md) | 崩溃时待定的审批会得到决定 | 低 | 已修复：[3718a7d](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/3718a7d366bac4e6a66718c8c7f26ff2ec3a27dc) |
| [7](07-stale-version-link/README.md) | 版本链接只返回该版本的内容 | 低 | 已修复：[93f6850](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/93f6850f116935e810f5add91c36e0e021db13e2) |
| [8](08-steer-split-loses-prompt/README.md) | 在任意崩溃前缀下，插话之后的消息仍在某个队列中 | 中低 | 已修复：[7340054](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/7340054bdf0702344f503850ee091b13c0042dc2) |
| [9](09-unsettled-job-registration/README.md) | 每个任务登记都有对应的结算记录 | 低 | 已修复：[6f767f7](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/6f767f7867b1caf7a48db6767b563e37b3c63d80) |
| [10](10-cancel-drops-claimed-prompt/README.md) | 普通 Web 停止保留已领取、未写入历史的输入 | 中 | 已修复：[e103809](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/e10380951152cb8e4d324526b2aa2b00707bdfbc) |
