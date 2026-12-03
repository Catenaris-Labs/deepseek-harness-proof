# findings

我们写下的规格中，在真实实现上不成立的 10 处。每处一个文件夹，内容包括现象、触发条件、证据、模型定理、修复和复核意见。总体说明见 [`summary.md`](../summary.md) 第二部分，每处对应的性质见 [`docs/PROPERTIES.md`](../docs/PROPERTIES.md)。这些结论都没有报告给上游。

| # | 应当成立的性质 | 严重度 | 状态 |
| --- | --- | --- | --- |
| [1](01-duplicate-batch-ids/README.md) | 同一批工具调用的日志总能读回 | 高 | 已修复：[2e2cda1](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/2e2cda11a25a385e3bf01b2d722f95835ab2f4a5) |
| [2](02-claimed-prompt-lost-on-crash/README.md) | 已受理的消息在崩溃恢复后仍会交付 | 中 | 已修复：[38ca760](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/38ca7609ad658161f373859691af06b120e26b8b) |
| [3](03-unstarted-card-header/README.md) | 冷加载后，未启动的工具卡保留工具名和参数 | 中低 | 已修复：[7cd1a52](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/7cd1a52a6b71911bdb1e608848bbf605253eb5ff) |
| [4](04-reused-id-merges-cards/README.md) | 每次调用对应一张独立的工具卡 | 中低 | 已修复：[f29dacf](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/f29dacf65f1f3695d09a3f2e84ddacb3e5de8634) |
| [5](05-plugin-rewrites-identity/README.md) | 实际执行、日志与观察者看到的是同一个调用 | 低 | 已修复：[254a15c](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/254a15cc185759b71402aa765baff64036f6de95) |
| [6](06-pending-approval-undecided/README.md) | 崩溃时待定的审批会得到决定 | 低 | 已修复：[02783d8](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/02783d88dc10e455a475fed5969f58676218f721) |
| [7](07-stale-version-link/README.md) | 版本链接只返回该版本的内容 | 低 | 已修复：[850bdfd](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/850bdfde0fa181434897d921534262ddcaad65e6) |
| [8](08-steer-split-loses-prompt/README.md) | 在任意崩溃前缀下，插话之后的消息仍在某个队列中 | 中低 | 已修复：[f7140ba](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/f7140baced00e7dd4405ee1dc37df28d2f8ef77b) |
| [9](09-unsettled-job-registration/README.md) | 每个任务登记都有对应的结算记录 | 低 | 已修复：[805a09f](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/805a09f85acf79ac40b7bbd1b384f708ed65a084) |
| [10](10-cancel-drops-claimed-prompt/README.md) | 普通 Web 停止保留已领取、未写入历史的输入 | 中 | 已修复：[d953755](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/d9537550761820b5735c9bfa90ba1019dc0ef520) |
