# 单元 26 · 工具调用的执行与审计归属

在上游 `2e39e70` 和本地单元 21、23、25 补丁的构建中，Chrome 提交的普通工具批次和 Node PTC 调用都通过了身份核对。每轮同时覆盖一个允许调用和一个拒绝调用。两条真实轨迹均获 Lean 判定器接受，八份错配的观测副本均被拒绝。[Lean 模型与定理](../../../lean/properties/gate/unit26-call-identity/Unit26/Proofs.lean) · [Web 测试](../../../evidence/gate/unit26-call-identity/call-identity.e2e.ts)

## hook 的契约

前置策略可以允许、拒绝、取消或请求审批。守卫可以追加拒绝。执行包装器可以替换委托期间的取消信号，返回前应恢复原信号。后置策略可以调整结果。调用 ID、根 ID、agent、父 token 和本步骤的工具集在这些接口里均为只读。PTC 子调用使用独立调用 ID 和 token，以外层 token 为父，沿用根 ID、agent 和工具集。[上游接口](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/contracts.ts) · [hook 契约](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/events.ts) · [PTC 分派](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tool-executor-ptc/src/ptc.ts)

## 定理和实际观测

六条 Lean 定理覆盖子调用的继承关系、不同调用 ID 的兄弟节点可区分、各阶段的身份一致、拒绝轨迹没有工具体执行、子调用审计键的归属，以及判定器接受时执行轨迹与持久化键匹配。模型中根调用的日志键是会话与调用 ID。PTC 子调用的日志另外记录根 ID 和直接父调用 ID。运行时的父 token 通过外层执行对象与日志中的父调用 ID 建立对应。

| 真实 Web 用例 | 运行时和持久化记录 |
| --- | --- |
| 普通工具批次 | 两个调用共享同一步骤的 agent 和工具集，各自有独立的调用 ID 和 token。允许调用的工具体执行一次，拒绝调用的工具体执行零次。会话日志为二者各保存一条调用和一条结果，模型按原调用 ID 收到成功和拒绝。 |
| Node PTC | 外层 `run_code` 创建两个子调用。子调用继承外层 agent、工具集和根 ID，各自的父 token 均指向外层。允许和拒绝的子调用分别产生配对的开始和结束事件。外层模型结果中同时包含成功标记和拒绝原因。 |

测试从 Chrome 提交并取得会话 ID，按该 ID 读取持久化事件。临时观察器在前置策略、守卫、执行包装器、探针工具体和最终结果处记录身份，对 agent、工具集和 token 使用引用相等判断。两种模式均实际替换并恢复包装器的信号。每条真实轨迹另复制四份，分别改错结束事件的调用 ID、工具体的 agent、工具集或父 token，八次反向判定全部拒绝。

## 验证范围

真实用例使用脚本模型、两个无副作用的探针工具、每轮一个 agent，以及一层 PTC 子调用。外层传输工具通过包装器、子调用和落盘结果观测。agent 和工具集的引用可在进程内核对，持久化日志只提供会话与调用关联。多 agent 并发、任意嵌套深度的真实调用及第三方插件超出类型契约的行为仍未验证。上游在通知最终结果前才冻结执行对象，本单元的定理以 hook 遵守上述契约为前提。[上游执行流水线](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts)

复核运行 `./unit26-call-identity/run.sh --reporter verbose`。脚本先构建 Lean 判定器，再运行上游 Web 测试环境。
