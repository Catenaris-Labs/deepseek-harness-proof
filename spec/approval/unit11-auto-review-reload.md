# 单元 11 · 同一轮重载 Auto review

复查上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e` 在运行中的 Web Host 中重载 Auto review 的行为。合法调用仅写入临时工作区，脚本化审核返回允许。目标会话在重载前已明确选择 Auto。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

- **R1 卸载迁移。** Host 保持运行时，卸载 Auto review 将其活跃 Auto 会话迁移到 Full access。现有会话保持 Full access，直到用户再次选择 Auto；重新加载只恢复 Auto 选项。 [上游 Auto review 规格](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/README.md)
- **R2 旧审核结算。** 卸载取消仍在等待的旧审核。晚到的允许结果不得派发该调用，其落盘效果必须为空。已经完成的调用及其落盘效果应保留。 [上游卸载实现](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/src/index.ts)
- **R3 后续调用可继续。** 在 Full access 下，新请求由该模式正常处理。重新选择 Auto 后，新调用须接受新加载实例的独立审核，审核通过后须按普通工具规则执行。验收读取每个调用的错误码、对应文件内容和轮次边界。
- **R4 验证实际替换。** 开关插件包用例要求真实 Loader 移除原实例并加载新实例。文件热重载用例要求收到包含被监听模块的 `hmr/reload` 完成事件，并看到新 Loader 实例。相邻工具之间的测试在前一个结果记录后开始重载，挂起时序的测试在第一个审核尚未返回时开始重载。 [上游 HMR 实现](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/boot/hmr/src/index.ts)

[Lean 模型](../../lean/properties/approval/unit11-auto-review-reload/Unit11/Proofs.lean)用插件加载次数标识审核所属实例，表达卸载、重新激活和会话预设的独立状态变化。判定器比较真实调用结果、预设历史、审核请求和对应副作用。浏览器测试同时确认只有一轮开始与完成，旧实例发出的取消信号源于插件卸载。
