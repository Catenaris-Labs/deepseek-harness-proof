# 单元 10 · 同一轮切换 Auto review

复查 [#10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)，目标为上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e` 的 Web 组合。初始预设为 Workspace Write，实验 Auto review 插件已挂载并正常运行。

- **A1 待批请求保持原绑定。** 运行中的会话切到 Auto 后，原来的人工审批保留调用 ID 和审批 ID，并继续等待同一张卡的人工答复。切换本身不能批准调用或产生副作用。
- **A2 同一轮的后续调用进入 Auto review。** 后续合法的原生调用须通过审核。审核仍挂起时，该次调用不能产生副作用。审核返回允许后，只要调用方仍有效且其余执行检查通过，该次调用应实际执行。本轮应继续让模型收到工具结果。
- **A3 显式取消优先。** 如果用户在审核挂起时停止该轮，晚到的允许结果不能启动已取消的调用。中止后的文件状态应保留已完成调用的效果。
- **A4 结果可核验。** 人工批准、审核输入、真实工具结果及其副作用须归属到相应的调用。原帖中的完成状态可以与工具错误同时出现，所以结算检查同时读取每次调用的错误码、标记文件和 `read` 返回的内容。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

规格来源见上游的[权限预设](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/interaction/permission-presets/README.md)、[Web 权限控件](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-permission-presets/README.md)和 [Auto review 实现](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/auto-review/src/index.ts)。

[Lean](../../lean/properties/approval/unit10-auto-review-switch/Unit10/Proofs.lean) 以调用 ID 保存状态。切换修改本轮预设，已有调用仍按其状态结算。待批和待审调用先经过相应状态转移，处于可派发状态的调用才可执行。判定器检查四种场景下的人工答复、进入审核的调用编号、等待期间的副作用、最终副作用和错误码。浏览器测试另外核对日志事件顺序、调用 ID、浏览器中的审批与最终回复。
