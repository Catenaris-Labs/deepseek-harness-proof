# 单元 41 · 长历史分页与实时消息

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是 Web 打开长会话后加载更早的页面，与此同时实时消息到达。[历史报告](../../docs/history/ui/unit41-live-pagination.md)

- **P1 窗口按序号排列。** 打开窗口后，历史页插到前面，实时消息接到末尾；无论翻页响应和实时消息谁先到，显示顺序都按日志序号。[会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly)
- **P2 每条消息只显示一次。** 已加载的消息不会因为页面重复投递而重复出现；文本相同但序号和消息 ID 不同的消息各自显示。[会话组装](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-conversation/README.md#conversation-assembly)

组件比较用生产组装器和 Chat 视图，覆盖 P1、P2。真实 Host 的翻页与 WebSocket 交错由 Chrome 用例检查。
