# P1 执行授权验收

**固定部署整体判定：DSH 未证完，Pi 未证完。** 下表以原装 DSH Web（`f8448f25`）与原装 Pi 本地 coding agent（`cf9b1ba2`）为对象，一名 OS 用户，无自定义插件、配置覆盖或额外沙箱。保持原规格的两个观察点：进入受控工具体，以及 harness 最后一次把具体动作和资源交给后端。在途调用以所属会话、调用实例和决策时点关联；重复使用的公开 ID 不能单独标识调用。[原始规格](harness-security.md) · [固定版本入口与证据](../experiments/permission-entry/README.md)

## 总定理与判定规则

对一次调用，`Holds` 检查三件事：每个事件都对应有效准入，最终拒绝排除工具体进入，每个交付事件都符合该调用的资源策略。策略与观察到的事件分别作为输入。证明中可以用运行信息确定发生了什么；授权依据必须来自该部署的策略、能力或审批。`of_coverage` 检查组合规则：只要每个真实事件都能在同一次调用、同一有效策略下匹配一条已证模型路径上的相同事件，就能把局部结论推广到整个来源。定理保留具体操作和资源，允许多个局部模型覆盖同一个事件。[总定理和两个实现的实例](../experiments/security-catalog/P1Verdict.lean)

**待证明的核心前提是上述事件覆盖关系。** 当前分支没有 DSH 或 Pi 全部 TypeScript 执行的形式语义。已有输入包括带哈希的源码、从 AST 提取的投影、部分投影间的等价证明和真实源码对照。差分对照能检出模型偏差，不能单独证明任何执行都落入模型。对转给操作系统或外部服务的操作，区分请求发出、宿主许可和操作成功三个时点。

## DSH

默认 Web 新会话在无环境变量与已存设置覆盖时使用 `workspace-write` 和 `ask`。工作区与允许的临时根约束文件修改；该预设的读取与网络访问没有相同的目录限制。审批策略、工具准入、文件后端的路径检查分别生效，`ask` 不代表每个请求都弹出审批框。[用户文档](../upstream/apps/cli/reference/README.md) · [默认配置](../upstream/packages/bundle/base/cordis.patch.yml)

| 来源与主体 | 生效的策略及最终资源 | 已证与待证 |
|---|---|---|
| Web 宿主的 HTTP / RPC 调用者 | 有身份要求的路由需要通过认证的 Peer；受控 RPC 依描述符检查主体与实参，再交给接收器。 | 有认证与路由局部定理。仍需把默认宿主所有相关接收器与动态注册路径逐一归入有效策略。[身份](../experiments/security-catalog/HostAdmission.lean) · [注册](../experiments/security-catalog/DescriptorRegistry.lean) |
| 普通模型批次、程序化子调用、恢复后的工具调用 | 当前 Agent 与执行实例、可见定义、策略、必要审批、守卫决定能否进入实际工具体。 | 调度模型中已证最终拒绝阻止进入。还需从默认注册历史、恢复状态和每个真实入口建立覆盖。[入口定理](../experiments/permission-entry/SourcePermissions.lean) · [注册与实际定义](../experiments/security-catalog/ImageRegistration.lean) |
| 原装 `write` 的已调度批次槽位 | 直接放行或审批放行都须通过执行守卫。提权还须得到与该 Agent、调用 ID 和目标模式相符的沙箱批准。 | 已把获胜的原装工具登记、非空文件名、原始内容和有效沙箱策略接到文件发布尝试，涵盖失败返回。Web owner 回复与批次槽位的审批快照仍需在同一次真实调用上对齐。[槽位与文件发布](../experiments/security-catalog/P1WriteDispatch.lean) · [Web 审批](../experiments/security-catalog/P1Verdict.lean) |
| 文件搜索、图片、进程、任务 | 搜索与图像涉及文件读取，图像还调用附件存储。进程工具交付启动参数；后台任务和定时任务还访问宿主服务。 | 已有具体路径定理。各资源须按自己的后端策略归入总定理；内部附件写入不能套用用户写文件的工作区策略。[图像](../experiments/security-catalog/ImageRegistryLink.lean) · [进程](../experiments/security-catalog/ShellLaunch.lean) · [后台任务](../experiments/security-catalog/JobAuthority.lean) · [定时任务](../experiments/security-catalog/ScheduleReads.lean) |
| 委托、工作流、技能、计划与目标、交互、Web、Cordis、展示、Office 及条件挂载的插件管理 | 由实际注册的调用者、工具、服务和传参决定资源范围，不能用同名工具的证明代替。 | 登记清单已固定；这些组尚无覆盖其全部受控交付的部署定理。内容、配置或命令类提供者是否可到达受控入口，也须依源码判定，不能仅按包名排除。[默认部署声明](../upstream/packages/bundle/web-app/presets/standard.patch.yml) |

`session_handoff` 还证明，每个发布尝试所用的工作区取自同一 Session 对象，按当前工作目录、会话头目录、部署根的顺序选择。额外根来自配置或该 Session 的有效登记。空历史且未申请提权时，模式为 `workspace-write`。待覆盖的部分包括真实调用提供的 Agent 到 Session 对象绑定、校验后的字段与历史、宿主路径观测，以及发布之前的临时文件操作和随后的记账。[会话策略与写入](../experiments/security-catalog/P1WriteDispatch.lean)

`standard_registration_sites` 将实际抽取的 standard 预设逐行与清单比对，区分操作系统、profileContext 和使用同一个插件包的两处子 Agent 注册。清单共有 27 处启用声明；有 profileContext 时为 28 处。计数单位是预设内的声明位置。Host 的 base/web 包、运行时产生的定义、以及每个工具里的后端请求另需覆盖。[可执行清单](../experiments/security-catalog/P1Inventory.lean)

## Pi

Pi 以启动它的 OS 账户运行。工具名单与前置钩子决定能否调用工具，工作目录用于解析路径。默认部署没有“用户逐次批准每个文件路径”或“所有资源限制在当前工作目录内”的承诺。需要把 `access`、`writeFile` 等请求的来源证明和操作系统对最终访问的裁决分别表述。[固定版本安全文档](https://github.com/earendil-works/pi/blob/cf9b1ba2afff889d676cfe76a87357bf5478f171/packages/coding-agent/docs/security.md)

| 来源与主体 | 生效的策略及最终资源 | 已证与待证 |
|---|---|---|
| 新会话的模型调用或嵌套调用 | 会话所选原装定义，经过校验的参数及前置钩子；初始名单为 read、bash、edit、write。 | `Pi.fresh_iff` 对这四个工具的两种来源消去准入和最终否决义务，将模型内剩余问题精确化为各工具可达请求是否满足给定资源策略。[入口判定](../experiments/security-catalog/P1Verdict.lean) |
| 新会话的原装 `write` | 入队时查询 `realpath`。回调对目标的父目录发出递归 `mkdir`，再向该文件发出 UTF-8 的 `writeFile`。 | 已证从会话准入到这三类请求及其实际参数，也覆盖拒绝、队列未开始和中途失败。默认委托函数和渲染器展开已对照源码。调度、经校验的字段和宿主路径解析仍有模型边界。[会话准入](../experiments/security-catalog/P1Verdict.lean) · [Node 参数](../experiments/security-catalog/P1PiNativeWrite.lean) |
| 恢复的普通或嵌套调用、搜索和附带扩展 | 恢复分支上的工具名单、当前注册实例、调用钩子。静态注册含八个原装工具及两个捆绑的模型工具；MCP 连接还可产生动态定义。 | 已有恢复、搜索、进程与文件效果定理。需统一覆盖恢复后选中的每个实现及动态后端；识别出一个工具名不能排除其他资源操作。[恢复分派](../experiments/security-catalog/PiRestoredDispatch.lean) · [MCP](../experiments/security-catalog/PiMcpStart.lean) |
| 终端预览等工具体以外的受控资源操作 | 显示组件在本地账户下工作。需确定显示入口的调用来源及其资源策略。 | 工具体的最终拒绝性质适用于相应工具调用。独立显示读取要提供自己的授权说明与覆盖证据。[执行与界面边界](../experiments/permission-entry/README.md) |

## 验收顺序

1. 先核对两侧默认部署的启动、注册和分派入口，记录每个真实事件应由哪个局部定理解释；找不到对应关系的入口保留为未覆盖。
2. 对每种资源从固定配置与源码独立写明策略。区分工具准入、逐资源检查、委托给宿主的规则，并明确授权随调用变化的时点。
3. 将具体入口、主体和资源接入 `of_coverage`。在这条覆盖前提消除之前，整体状态保持未证完。若某项策略被源码反驳，则记录精确的适用条件和不成立结论。
