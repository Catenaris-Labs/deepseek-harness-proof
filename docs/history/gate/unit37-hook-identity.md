# 单元 37 · 可信插件的调用身份与审批绑定

**结论。** 在从干净的 `2e39e70` 独立构建的 Web Host 上，常规批准和拒绝均与日志、工具体及最终结果对应。三个身份字段在最终结果通知前仍是可写属性，故这两条正常轨迹不能证明可信 JavaScript 插件改写身份后仍然对应。另两例在测试探针上提前锁定字段，实际写入尝试均失败，原审批绑定得以保留。单元 37 未修改产品实现。[真实 Host 与 Chrome 用例](../../../evidence/gate/unit37-hook-identity/hook-identity.e2e.ts)

## 哪些字段允许改

| 阶段或字段 | 接口契约 |
| --- | --- |
| `callId` | 标识当前调用。已建立的调用不能通过 hook 改号。审批的请求 ID 是另一个值，由审批服务分配。 |
| `agent` | 调用所属的 agent 引用只读。审批服务使用该 agent 的会话。 |
| `toolSet` | 当前步骤已经解析的工具集引用只读。此次规格检查引用身份。 |
| 前置策略与守卫 | 策略返回允许、拒绝、取消或请求审批，守卫可以追加拒绝。 |
| 执行包装器 | 可以临时更换 `signal`，委托结束后恢复原信号。两条批准轨迹均实际执行了这个操作。 |
| 后置策略与观察者 | 后置策略可以通过返回值调整结果。最终观察者接收冻结的执行对象。 |

以上约束取自 [ToolExecution 与 ToolDispatchExecution](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/contracts.ts)、[hook 定义](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/events.ts) 和[审批服务](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/interaction/user-approval/src/index.ts)。本地执行管线这三个字段的定义与固定版本相同。测试范围为单个会话中的一次 Native 根调用；其他步骤合法创建新调用、PTC 派生新 ID、修改引用指向对象的内部状态均不在本单元范围内。

## 原版 Native 根调用的字段来源

本节读取 Git 提交 `2e39e70496aa02986ca6a820c5d497e816b69d7e` 的源码。最初的 Web 回归使用了项目已有补丁，随后用同一固定版本的全新检出复核。这里跟踪启用会话日志的普通 Native 调用，从模型声明到正常结果落盘。

| 字段 | 审批请求取值 | 工具实际执行时取值 | 持久化记录取值 |
| --- | --- | --- | --- |
| `callId` | 从该次执行上下文读取调用 ID。审批服务另行生成审批 ID。 | 工具体接收执行上下文，其中初始调用 ID 来自模型声明。 | `approval/asked` 写请求携带的调用 ID；`approval/decided` 写审批 ID。批次的 `tool/call` 和 `tool/result` 都以同一模型声明的 ID 标记；结果另外引用该调用事件的序号。 |
| `agent` | 审批请求携带 agent 引用，审批服务据此选定会话，申请和决定写入该会话。 | 批次最初收到发起步骤的 agent。工具查找使用执行上下文中的 agent 作用域，工具体接收该上下文。 | 工具调用与结果写入批次输入 agent 的会话。会话归属可以核对，日志没有保存可与工具体比较的 JavaScript 对象引用。 |
| `toolSet` | 审批请求和决定均没有这个字段。 | agent 在步骤准备时解析工具集并传给批次；执行器用上下文中的工具集和 agent 作用域查找工具定义。 | 这条路径的审批申请、决定、工具调用和结果均无独立的步骤工具集标识。 |

步骤输入和批次中的调用声明可从两处核对。[步骤工具集](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/agent.ts#L298) · [Native 批次输入](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/batch.ts#L55)

审批服务一次性选定会话和审批 ID，随后用同一 ID 记下决定。批次结算分别保存原调用声明和启动事件序号，写结果时沿用两者。因此可以从日志回答“这条决定属于哪次申请”和“这条结果属于哪条启动事件”。[申请和决定](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/interaction/user-approval/src/index.ts#L243) · [批次日志](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/batch.ts#L243)

批准结果表达本次请求获准，分派还会检查守卫和工具可见性。在所查路径中没有发现把批前保存的 `(callId, agent, toolSet)` 与工具体实际收到的三项逐一比对的步骤。审批 ID 与结果来源序号分别保证两组日志的关联，二者都不能单独证明这组三元组全程相等。[执行管线](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts) · [可执行工具查找](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/index.ts#L251)

## 每条轨迹如何核对

脚本模型声明一个返回标记字符串的工具。测试插件在前置策略要求人工审批，真实 Chrome 点击允许或拒绝。点击前确认工具体尚未进入。Host 记录前置策略、守卫、包装器、工具体、后置策略和结果观察者实际看到的调用 ID、会话以及 agent 和工具集的对象引用。审批请求还通过独立的 `approval/request` 监听器核对 agent、会话和调用 ID。轮次结束后，通过持久化服务重新打开该会话。[测试代码](../../../evidence/gate/unit37-hook-identity/hook-identity.e2e.ts)

- 工具声明、`tool/call`、`approval/asked` 和 `tool/result` 的调用 ID 必须相同。
- `approval/decided` 必须引用这次 `approval/asked` 的审批 ID。结果必须通过 `sourceEventSeqs` 精确引用此次 `tool/call`。
- 批准的探针只进入工具体一次并返回标记；拒绝的探针不进入工具体，结果为错误。审批日志没有 `toolSet` 字段。会话和调用 ID 相同不足以证明执行时工具集引用相同。

| 场景 | 审批、执行与审计 | 三字段运行时保护 |
| --- | --- | --- |
| 原样 Host，批准 | 对应，工具体 1 次 | 策略、守卫、包装器、工具体、后置阶段均可写；最终通知时全部锁定 |
| 原样 Host，拒绝 | 对应，工具体 0 次 | 策略、后置阶段均可写；最终通知时全部锁定 |
| 测试探针提前锁定，批准 | 对应，工具体 1 次 | 批前和批准后的包装器对三个字段逐一写入，均被拒绝 |
| 测试探针提前锁定，拒绝 | 对应，工具体 0 次 | 批前对三个字段逐一写入，均被拒绝 |

四例还在最终结果观察者对已冻结对象尝试写入不同的惰性值，三字段均保持原值。原样 Host 的在途阶段读取真实属性描述符；该路径没有携带替换后的身份继续分派。测试锁只保护当前探针的三个属性，既不冻结整个 agent 或工具集，也不改变产品的默认行为。没有实测成功改写后发生错批、跨 agent 执行或审计错配。

## Lean 证明与判定

规格把一次批准绑定到会话、调用 ID、agent 引用和工具集引用。7 条定理覆盖原身份获准、拒绝不授权、三个字段分别改变时原批准不能沿用、只换工具集时持久化审批键仍可相同，以及检查通过的工具体观测必定对应批准的身份。最后一条直接使用判定器检查各阶段的谓词。[Lean 模型与定理](../../../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean)

4 条真实 Host 轨迹均通过绑定检查。对「每个观测阶段均强制只读」的单独判定，原样 Host 两例被拒绝，测试锁对照两例通过。5 类反向观测均被拒绝，分别为决定引用错误审批 ID、结果引用错误来源序号，以及批准轨迹中工具体的调用 ID、agent 引用、工具集引用各自被替换。这些反向检查改动的是观测副本。

**三方独立证据。** 第 8 条定理 `same_requires_three` 证明，审批请求、工具体、持久化日志的字段全部存在且相等时，三方比较才返回一致。出现两个不同的已知值就返回错配，其余情况返回证据不足。判定器先核对审批 ID、结果的来源序号和事件顺序。在正常批准用例中，调用 ID 三方一致；agent 引用只在审批请求与工具体中可比；工具集引用只有执行侧可见。测试锁的批准对照得到相同结果。原样 Host 实际改写后继续分派的三种场景仍未验证。

### 干净版本复核与日志判别能力

独立检出 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，离线安装锁文件中的依赖，运行 `pnpm run build:artifacts`，8 个构建步骤全部通过。以 `DSH_UNIT37_UPSTREAM` 指向该检出再运行本单元，四条 Chrome 轨迹全部通过，运行后该检出的 Git 状态干净。两条采用常规执行对象，另两条使用测试探针锁。每条都核对了审批请求没有 `toolSet` 字段，读回的声明、申请、决定、调用和结果包含 `callId`，没有名为 `agent` 或 `toolSet` 的字段。该证据限于此文本工具和这些事件。

新增 3 条定理，总数为 11。给定两个不同的执行身份，只要它们有相同的记录键，就不存在一个仅接收批准键与执行键、又能对所有身份正确判定完整相等性的函数。具体到 `(session, callId)`，模型中同一会话、同一调用 ID 的两个身份可以有不同 agent 引用。另一条定理证明，三方比较报告冲突，当且仅当至少两方实际提供了不同的已知值。判定器还核对了模型声明与调用开始的 ID；只改观测副本中声明的 ID，两条获准轨迹均被拒绝。这些定理讨论记录能区分哪些抽象输入，未判断不同身份是否在原版 Host 可达。[证明](../../../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean)

### 批准后身份变化的条件定理

三条定理直接约束现有 Lean 三方证据判定器 `directEvidence`。选取一条普通 Native 根调用，假定批准已经发生、分派到达唯一的工具体、结果已经写入原批次会话，且审批决定和工具结果各自正确引用原申请和启动事件。批准前的步骤快照与工具体快照独立取值。模型按前文所列固定版本的源码对应关系读取各个字段。

| 条件 | 对任意满足条件的轨迹，Lean 证明的结论 |
| --- | --- |
| 工具体仍在原会话，调用 ID 变了 | 审批与落盘结果都保留原 ID；工具体 ID 与结果 ID 不等，判定器报告冲突。 |
| 工具体收到不同的 agent 引用 | 审批 agent 与工具体 agent 不同，日志仍属于原审批会话。两个引用对应同一会话时报告引用冲突；对应不同会话时先报告会话不同。 |
| 工具体仍在原会话，步骤工具集引用变了 | 完整快照的绑定谓词为假。仅用审批请求、工具体与持久化记录作三方判定时得到“证据不足”。对引用的这个结论不涉及两个工具集的内容是否相同。 |

另有一条存在性定理验证每对抽象快照均有满足这些来源条件的模型轨迹。一次批准后能否在真实 Host 到达相应工具体仍属运行时可达性问题。构建核验可运行 `(cd lean/properties/gate/unit37-hook-identity && lake build)`。[Lean 定理及其前提](../../../lean/properties/gate/unit37-hook-identity/Unit37/Proofs.lean)

### 成功结算与工具体入口

在同一干净构建上新增一条固定返回值的对照。两次独立的 Chrome 会话都明确批准同名工具、同一调用 ID 与相同参数。两份落盘记录均为成功，结果文本逐字相同。各自的决定均引用本轮审批 ID，结果均引用本轮启动事件。独立工具体探针给出了不同的进入次数。

| 获准后的路径 | 落盘结果文本 | 工具体进入次数 |
| --- | --- | --- |
| 执行包装器委托给工具体 | `U37_BODY` | 1 |
| 执行包装器直接返回预设的相同文本 | `U37_BODY` | 0 |

固定返回值用例模拟缓存命中。两例均保留原调用身份，审批 ID、会话和时间分别由各自的运行生成。无工具体的轨迹送入原三方判定器后，三个字段都得到 `no unique body`。原四例连同新增对照共 5/5 通过。这个对照限定了从正常结算能推出的结论；原版 Host 在三个身份字段改写后的运行时可达性依然没有实测。[复核用例](../../../evidence/gate/unit37-hook-identity/hook-identity.e2e.ts) · [入口条件与不可判定性证明](../../../lean/properties/gate/unit49-tool-contract/Unit49/Proofs.lean)

在已构建的上游检出旁运行 `./unit37-hook-identity/run.sh --reporter verbose`。脚本先构建 Lean 判定器，再运行 Host 和 Chrome。临时模型脚本与测试日志无需入库。
