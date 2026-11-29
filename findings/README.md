# findings

我们写下的规格中，在真实实现上不成立的 10 处。每处一个文件夹，内容包括现象、触发条件、证据、模型定理、修复和复核意见。总体说明见 [`summary.md`](../summary.md) 第二部分，每处对应的性质见 [`docs/PROPERTIES.md`](../docs/PROPERTIES.md)。这些结论都没有报告给上游。

| # | 应当成立的性质 | 严重度 | 状态 |
| --- | --- | --- | --- |
| [1](01-duplicate-batch-ids/README.md) | 同一批工具调用的日志总能读回 | 高 | 已修复：[204dcb7](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/204dcb73b8d7b8ab0bdc1332ed6d4ce59bc91ecf) |
| [2](02-claimed-prompt-lost-on-crash/README.md) | 已受理的消息在崩溃恢复后仍会交付 | 中 | 已修复：[48aadbc](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/48aadbca73fe1fd83e10a906eb3b391b57364fe5) |
| [3](03-unstarted-card-header/README.md) | 冷加载后，未启动的工具卡保留工具名和参数 | 中低 | 已修复：[e81e743](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/e81e7437aeaabf9696cd180bee6606f6ac02bffc) |
| [4](04-reused-id-merges-cards/README.md) | 每次调用对应一张独立的工具卡 | 中低 | 已修复：[bfb6a23](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/bfb6a23508d68d6589f2ac0c19fcee2e48f1c74b) |
| [5](05-plugin-rewrites-identity/README.md) | 实际执行、日志与观察者看到的是同一个调用 | 低 | 已修复：[d4ff44d](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/d4ff44de9170a2b8791d2acb9b712f4a380255a5) |
| [6](06-pending-approval-undecided/README.md) | 崩溃时待定的审批会得到决定 | 低 | 已修复：[f869d27](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/f869d27616c8f5529b3fb5f82e71abfbcf4a1519) |
| [7](07-stale-version-link/README.md) | 版本链接只返回该版本的内容 | 低 | 已修复：[93ab958](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/93ab9588a6f13fac2967be3b7f7e1d9a4a67e23f) |
| [8](08-steer-split-loses-prompt/README.md) | 在任意崩溃前缀下，插话之后的消息仍在某个队列中 | 中低 | 已修复：[bef0e74](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/bef0e745673c87f349a2e2a124197f26c66c3023) |
| [9](09-unsettled-job-registration/README.md) | 每个任务登记都有对应的结算记录 | 低 | 已修复：[3d61fc6](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/3d61fc6402cde17cde2f60e84da45b0533c0e3db) |
| [10](10-cancel-drops-claimed-prompt/README.md) | 普通 Web 停止保留已领取、未写入历史的输入 | 中 | 已修复：[0100a11](https://github.com/VeriInfra-Lab/deepseek-harness-fork/commit/0100a11c8cec899d642937fd108395b129e362b6) |
