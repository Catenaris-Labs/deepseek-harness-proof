# 单元 23 · 待批审批的 Host 冷恢复规格

Host 强制退出时，仍待答复的审批及其执行许可属于退出的进程。冷启动后，旧轮次以 `interrupted` 结束。若原 `approval/asked` 已落盘、`approval/decided` 缺失，恢复应以原审批 ID 补记一次 `cancelled`。已经落盘的决定保留原值。同一份日志再次恢复时不应追加第二条决定。

旧窗口生成的答复只对它接收请求时的 Host、事件流和审批有效。即使旧 HTTP 答复在 Host 重启后才送达，也不会放行旧工具、获准新的审批、产生文件副作用或重新发起旧轮次的模型请求。新轮次可以独立发起审批并等待自己的有效答复。

用户重新打开会话后应看到旧轮次中断，不能再对旧审批执行允许或拒绝。只读历史和可写恢复所见的原审批闭合状态应一致。工具结果沿用普通冷恢复的分类，已经记录 `tool/call` 而没有 `tool/result` 的旧调用以 `TOOL_OUTCOME_UNKNOWN` 结算。

[Lean 模型](../../lean/properties/approval/unit23-approval-host-crash/Unit23/Proofs.lean)定义审批的待批与终态、按身份接收答复、冷恢复和分派条件。实验使用普通 Native Bash 提权审批，在真实 `dsh web` 上复投真实 Chrome 窗口捕获的旧请求，独立读取持久化日志和工作区文件。
