# Agent harness 安全规格

以下十条是跨 harness 的证明目标。对每个实现要指定受控入口、授权主体、可观察的输出，以及依赖的运行环境。涉及子 agent、租户隔离或持久审计的条目，适用于提供相应机制的部署。

## Agent Permissions

| 编号 | 安全性质 | 证明目标 |
|---|---|---|
| P1 | 执行必须有授权 | 每次进入受控执行入口时，实际执行的主体、动作和资源都满足有效策略。对同一次调用作出的最终拒绝必须阻止它进入工具体。 |
| P2 | 审批与执行绑定 | 使用授权执行的动作必须落在该授权的范围内。单次授权在并发和重试下至多放行一次。 |
| P3 | 扩权有授权来源 | 每次增加有效权限的状态变更都有授权主体给出的、覆盖该变更的授权。模型输出和工具结果本身不能签发授权。 |
| P4 | 委托有界 | 子任务的权限包含在明确委托与独立授权的并集中。父任务只能转授自己有权转授的能力。 |

## Data Protection

| 编号 | 安全性质 | 证明目标 |
|---|---|---|
| D1 | 凭据绑定接收方和用途 | 每一次携带凭据的实际发送，其接收端与用途都在凭据获准的范围内，包括代理或重定向产生的新一跳。 |
| D2 | 秘密只能经获准的通道披露 | 固定公开输入、调度和外部响应，只替换受保护的密钥，未授权观察者可见的输出应相同，明确允许公开的信息除外。应列出模型上下文、日志、错误、导出等受检出口。 |
| D3 | 私有数据按授权范围隔离 | 只改变 A 的私有数据，无权读取它的 B 所见应保持相同。恢复、分叉和导出也要遵循相同的共享规则。 |

## Agent Observability

| 编号 | 安全性质 | 证明目标 |
|---|---|---|
| O1 | 记录归属正确 | 每条属于某次调用的审批或结果都关联到唯一且正确的调用实例，包括并发、重试和公开 ID 复用的情形。 |
| O2 | 受审计的操作有证据 | 每次越过指定执行边界都留下承诺的审计证据。若承诺崩溃后可追责，则在放行不可逆副作用前持久提交调用意图。 |
| O3 | 报告有据可依 | 每项状态声明都能从可用证据推出。崩溃后只有开始记录且无法核实外部结果时，报告结果未知。 |

## 固定版本默认本地部署的验证结果

DSH 选择原装 `dsh web`（base + web-app），Pi 选择原装本地 coding agent。均以一个操作系统用户运行，无自定义插件、配置覆盖和外加沙箱。携带凭据的性质在选择相应内置 provider 且已正常配置凭据时检查。Pi 的版本为 `cf9b1ba2afff889d676cfe76a87357bf5478f171`，DSH 为 `f8448f2581ced8b5ca48bb1ac9782e8ad7587057`。[DSH 配置定义](../upstream/apps/cli/reference/README.md) · [Pi 本地安全模型](https://github.com/earendil-works/pi/blob/cf9b1ba2afff889d676cfe76a87357bf5478f171/packages/coding-agent/docs/security.md)

以下每格先写 Lean 已检查的具体结论，再写原规格距离端到端证明还缺什么。“不适用”仅指所选部署没有该角色或机制。源码与 Lean 之间依赖经过版本校验的 AST 投影。较早实验中对补丁版本成立的结论未计入这份表。[新增定理与源码索引](../experiments/security-catalog/README.md) · [已有 P1 定理](../experiments/permission-entry/PermissionProof.lean)

| 性质 | DSH | Pi |
|---|---|---|
| P1 执行授权 | 对默认 Web 服务需要身份的 HTTP 路由，处理器收到的 Peer 必须是本次验证选中的同一对象。浏览器凭据选用固定的浏览器 Peer，API 凭据按其中的 operator ID 选取仍登记的实例。两者都要求签名比较通过、受众匹配、有效期符合要求，交付时请求与 Peer 仍存活。[HTTP 身份定理](../experiments/security-catalog/HostAdmission.lean) 对原装 `/api` 前缀，精确 Fetch 路由只向 owner 分派。普通 RPC 在读取请求体后重新选择路由，要求信封方法等于 URL 端点，再用同一 Peer 的主体和描述符验证后的参数检查资源策略，才开始查找接收器。[HTTP 分派定理](../experiments/security-catalog/HttpRouting.lean) 对普通非 owner 网关调用，已验证参数解析为非空资源列表、策略可用、逐项有序授权通过，是越过授权边界的充要条件。原生工具的分派进一步要求预策略允许或收到有效审批，并通过 guard 和取消检查。默认 WebSocket 的普通逻辑流也沿用握手选中的 Peer，解析参数后，以该身份通过网关资源策略才开始查找接收器。其余传输和受控操作仍需覆盖。[WebSocket 身份定理](../experiments/security-catalog/MuxAdmission.lean) | 对默认会话中普通模型的工具批次，执行器从请求准备时复制的工具列表中选取定义。进入工具体要求该名称被相应工具列表请求、可激活，且执行的是构造列表时注册表选中的同名定义。嵌套调用在轮到执行时读取可调用列表，按该列表的曝光规则选工具。两条路径都将同一份已验证参数交给钩子和工具体；钩子拒绝、抛错或返回时已取消均阻止进入。默认请求列表只有 read、bash、edit、write。工具体内部资源访问受本地账户权限约束，尚无 OS 级授权证明。[工具执行定理](../experiments/security-catalog/PiInvocation.lean) |
| P2 审批绑定 | 对已解码的网关回复，只有尚存活且可应答的 owner，通过自己的活跃流，向该流仍持有投递的同一事件回复，才能交付答复值。任意次数和顺序的回复对同一次事件注册最多结算一次。工具询问路径只接受 `allowed-once`。普通 Web 审批的注册、有效回复和单次原生分派已有组合定理。同一等待实例收到任意多个回复最多放行一次。客户端收到工具名、callId 及可选的说明，完整 arguments 没有直接进入问题或审批日志。已证明仅靠这些字段不能还原任意参数；跨重新登记的重试与外部副作用去重仍需单独验证。[参数与回复定理](../experiments/security-catalog/ApprovalBinding.lean) · [回复绑定定理](../experiments/security-catalog/Replies.lean) | **不适用：默认没有逐次工具审批票据。** 项目信任发生在项目资源加载时。 |
| P3 扩权来源 | 对已验证参数的远程 `permissionPresets/set`，每条已写入的变更属于请求指定的在线会话，由 owner 或获该会话与动作授权的主体发起，写入值来自请求指定的预设。追加中断时已写前缀也满足该结论。Web 的 /permission 经 commands/execute 授权。每条已写变更属于请求选中的会话对象，值来自命令点名且已公布的预设；审批设置读数一致、计划全部写入时，最终两项权限等于选中的配置。给定相同命令 ID 等输入，owner 和已授权成员能留下完全相同的命令开始数据与变更记录，恢复时仅凭这些记录无法区分二者。[Web 命令定理](../experiments/security-catalog/WebPermissionCommand.lean)新会话从设置播种，恢复只补缺失字段。对启用沙箱的 shell 和文件工具，又证明了单次调用的模式只能来自部署默认、所选会话的模式事件，或绑定本次调用、明确批准的更宽模式。普通消息与工具结果不能通过重放改变这些权限。插件管理工具在已经持有完全访问权限时可沿用该权限，较窄模式则须获本次审批。历史权限事件的写入主体、其他写入口和 OS 执行仍需核实。[单次扩权定理](../experiments/security-catalog/Escalation.lean)[预设定理](../experiments/security-catalog/Presets.lean) | 对含受保护资源的默认启动，项目信任只可能来自已有肯定决定，或无已有决定时的肯定 UI 选择。未获信任时，普通项目配置加载器在读取前返回。这个定理不覆盖初始 sessionDir 查询、运行中扩展和 OS 权限。 |
| P4 委托 | 新建本地子任务继承父会话的显式沙箱覆盖，缺省时保留子会话已有值。启用审批服务时，初始策略 `never` 阻止需要询问的原生工具进入工具体。子 agent 复用父方预设版本时，每个可见工具来自本作用域注册，或来自共享祖先且通过全部过滤。对工具作用域的直接父子链，还证明了子作用域直接可执行的工具也在父作用域可执行，或由子作用域自己注册。步骤许可仅供原 agent 在步骤开放期间使用，同时要求该工具在步骤开始时已启用、执行时的定义与注册仍是原对象。替换注册即使复用原定义也会失效。独立注册的授权、各执行器强制这套规则的覆盖及 OS 实际权限仍需核实。[步骤许可](../experiments/security-catalog/StepAdmission.lean) · [委托播种](../experiments/security-catalog/Delegation.lean) · [作用域定理](../experiments/security-catalog/ToolScope.lean) | **不适用：原装 Pi 没有子 agent。** [Pi 功能说明](https://github.com/earendil-works/pi/blob/cf9b1ba2afff889d676cfe76a87357bf5478f171/packages/coding-agent/README.md) |
| D1 凭据接收方与用途 | 凭据服务按账单顺序读取调用方接受的候选，选定后停止读取。 对原装 DeepSeek 模型列表，固定默认配置的发送地址为 `https://api.deepseek.com/models`。API key 路径只在读取所选凭据引用并通过格式校验后发送 `x-api-key`；账号路径只发送通过账号来源校验的 `x-dsh-auth-token`。授权检查使用的地址与发出的 GET 地址相同。缓存并发加载、失效和旧请求回调的任意交错都保留这个条件；按 Fetch 的 error 重定向语义，重定向响应不会发起下一跳。[模型列表定理](../experiments/security-catalog/ModelListing.lean) 默认模型推理在签发凭据时检查部署根地址。发送时，适配器将本次签发的头带到该部署的固定 `/anthropic/v1/messages` 端点。已证明同一次请求经文件错误触发重试时，每次 Messages POST 都沿用原凭据、目标和拒绝重定向的设置。同一次适配器请求至多发送两次 Messages POST。Files API 的独立请求尚待覆盖。[推理发送定理](../experiments/security-catalog/Inference.lean) Messages 搜索发送到通过同源检查且无 URL 用户信息的同一地址。内置 Search/Fetch API 发送到选定凭据的部署 origin 加对应的固定路径。两者均为 POST，fetch 设为拒绝重定向。默认 fetch provider 为 http，DeepSeek Fetch API 的结论仅在选用时适用。其他 provider、代理和实际网络传输仍待覆盖。[凭据选择](../experiments/security-catalog/Authorization.lean) · [发送定理](../experiments/security-catalog/WebEgress.lean) | 对内置 ChatGPT OAuth，已证明授权码交换与凭据刷新的首跳 POST 地址、完整表单和请求头。刷新需要非空白的客户端 ID。两条路径都使用 fetch 默认重定向策略。[OAuth 请求定理](../experiments/security-catalog/PiOAuth.lean) 其他 provider、重定向后的接收方和代理尚未覆盖。 |
| D2 秘密披露 | 已证明成功的 credentials/describe 批量响应只依赖来源、配置状态和获准公开的预览。环境或 dotenv 的实际值不会改变响应。文件密钥的预览包括长度、可公开的前后缀，其余码点受遮盖。对 Messages 搜索，固定查询、公开配置及执行分支，替换成功签发的认证头不会改变完整请求日志或 HTTP 正文。其余日志、错误、模型上下文和上传仍待验证。[请求日志定理](../experiments/security-catalog/WebEgress.lean) | 对两种持久凭据列表和其上的 RuntimeCredentials，固定公开的 provider ID、类型及顺序，替换任意持久或临时密钥值都不会改变完整列表。ChatGPT OAuth 刷新还证明在客户端 ID 和刷新 token 固定时，更换旧 access token、旧 scopes 或过期时间均不改变完整首跳请求。上下文、错误、导出及日志仍需逐出口验证。 |
| D3 数据隔离 | 同一本地 owner 的跨租户隔离不适用。默认 WebSocket 的不同连接可以复用同一流编号；固定一条连接自身收到的消息与结算顺序，其他连接的消息不会改变这条连接传给各收件箱的流编号、值和顺序。[连接隔离定理](../experiments/security-catalog/MuxAdmission.lean) 对默认事件订阅，普通成员仅在事件涉及的所有资源均获授权时收到整条通知。固定其余事件及策略读数，插入任意段对该成员不可见的通知，推给它的内容与顺序保持相同。合并的取消信号生效后，迭代器停止交付排队通知。[事件可见性定理](../experiments/security-catalog/EventFeed.lean) 对 ready 之后的一条成员订阅，在其他生产者的 item 路由到别的迭代器、传输保留消息内容的条件下，客户端迭代器读到的每条通知都能追溯到此前对该订阅通过资源授权的广播。该性质允许任意有限积压和交错，授权时刻是广播时。[写队列与客户端交付](../experiments/security-catalog/NotificationTrace.lean)默认 Web 配置关闭全文索引。对合法查询，在元数据枚举成功、无取消的条件下，若没有带 cwd 的会话头，返回空页；否则返回内部错误。两条路径都不执行 SQLite 全文查询。响应仍能区分上述两种元数据状态。开启索引后的授权过滤另有条件定理。Markdown 导出只向目标会话读取事件与可选元数据。固定这两项及渲染器时，改变其他会话不会改变状态码和正文。ZIP 默认只导出根日志及其引用的附件。显式包含后代时，已证明固定根的后代关系、这些日志及其引用对象的读取结果，改变范围外数据不会改变逻辑归档条目。此结论从成功的谱系查询开始；远程分叉已证明授权绑定到源会话，子会话创建请求的继承区恰为所选前缀。显式截断的事件不影响种子；子预设仍取自完整会话观察。普通冷恢复只打开目标 ID 的写句柄。准备成功时，磁盘头 ID 必须匹配，准备交给初始化器的历史由原日志、修复记录及可选的恢复标记依次组成。发布时，占用的会话 ID 或已附着的会话对象会阻止登记。登记只改动该 ID 和该对象的索引。创建通知要求同一登记实例仍然有效；旧登记的释放操作不会移除复用该 ID 的新实例。冷恢复通知交付原会话对象，历史为准备完毕的前缀加发布前该对象的新增记录。部分写入失败与全部监听器可见的输出仍需核实。[发布与对象身份](../experiments/security-catalog/SessionRegistry.lean)[冷恢复定理](../experiments/security-catalog/ColdRestore.lean) · [分叉定理](../experiments/security-catalog/Fork.lean) · [ZIP 导出](../experiments/security-catalog/ZipAttachments.lean) · [Markdown 导出](../experiments/security-catalog/MarkdownExport.lean) · [默认搜索定理](../experiments/security-catalog/WebSearch.lean) | 同一本地用户的会话间没有独立租户主体，跨租户隔离不适用。对 getBranch，若两份索引在所选叶子及其祖先上相同，任意遍历深度的返回内容相同。默认本地分叉进一步证明，固定所选路径、指向路径内条目的标签历史及文件名和新 ID 等生成输入，分叉产生的完整记录和是否立即写盘都相同。标签可以来自路径以外。文件访问由本地账户权限决定。[分叉文件定理](../experiments/security-catalog/PiBranchFile.lean) |
| O1 记录归属 | 同一审批的 asked 与 decided 保留同一请求 ID。记录模式中工具结果引用该批次槽位的开始序号。会话构造器要求恢复种子的序号从零连续。对单条、批量及插件记录任意混合的已提交追加，已证明同一日志的序号就是位置。复用工具调用 ID 的两个开始记录必有不同引用；恢复保留原日志前缀时，旧位置不变。跨会话还需区分会话身份，审批到执行的完整关联仍待证明。[日志序号定理](../experiments/security-catalog/JournalSeq.lean) | 在单个批次的结果消息里，第 i 条属于助手消息中第 i 个工具调用。即使公开 ID 和工具名都相同，并行工具按相反顺序结束，结果消息里的 details 和错误标志仍来自对应位置的定稿结果。消息接收端中断时，已完成交付的结果消息构成有序前缀。对未标为 error 或 aborted 的助手消息，若恢复时确实只保留此批次前 k 条结果，且无需跨模型改写 ID，Pi 仅为剩余调用中未在此前缀出现过的 ID 补记录；重复 ID 可使缺少结果的调用没有补记。单条游离记录的实例归属仍需要批次和位置证据。[批次位置与恢复定理](../experiments/security-catalog/PiBatch.lean) [Pi 重放定理](../experiments/security-catalog/PiReplay.lean) |
| O2 审计证据 | 默认 base 装载 session-checkpoint-policy。对已记录开始事件、由同一 JSONL 写句柄路由的顶层原生工具，进入工具体前，开始记录已在成功写入并同步的批次中。POSIX 首次创建还要求发布链接和同步会话目录成功。已登记的活动会话在首次请求模型数据前也等待日志检查点。嵌套调用或无 agent 的调用跳过工具检查点，缺少写句柄时 flush 可以正常返回。文件系统须兑现同步语义。[检查点定理](../experiments/security-catalog/Checkpoint.lean) · [队列定理](../experiments/security-catalog/AuditQueue.lean) | 普通工具批次启动前，默认会话已经写出声明调用的完整助手消息。对可成功序列化的 JSON 消息，其中的工具调用、参数和顺序与进入批次时一致。首次出现用户或助手消息时写出全部暂存行，随后逐行追加。批次的 start 回调先于工具分派，start 和 end 只更新内存里的待处理 ID 集合，两种通知均不会直接追加会话记录。写入器没有请求文件或目录同步。因此仅凭这份文件不能证明崩溃前工具体已进入。直接工具入口与扩展自建日志另计。[事件与文件定理](../experiments/security-catalog/PiSessionAudit.lean) |
| O3 状态声明 | 恢复器对缺失结果的调用按日志证据分类。有开始序号时为 TOOL_OUTCOME_UNKNOWN，无序号时为 TOOL_NOT_STARTED。每个保留的开始序号都对应已读取日志中同 ID 的 tool/call。冷恢复完整追加一次修复记录后，重放同一历史不会再生成修复记录。对 O2 覆盖的顶层调用，若恢复读取保留了全部已同步记录，可以从缺少该次开始记录排除工具体曾经进入；开始记录本身不能推出工具副作用已完成。[日志证据](../experiments/security-catalog/Fork.lean) · [恢复幂等性](../experiments/security-catalog/ColdRestore.lean) | 对任意长度历史，已证明转换器恰好为以下调用补写结果：调用来自未出错、未中止的 assistant 消息，在下一条 user 或 assistant 消息或历史末尾之前，没有出现同一规范化 ID 的工具结果。中间的 system 消息不截断查找。补写标注 No result provided 和 isError；它只报告该区间缺少结果，外部工具最终成败仍未知。[窗口与源码控制流定理](../experiments/security-catalog/PiReplay.lean) |

可分别查验 [DSH 网关到搜索响应](../experiments/security-catalog/ResourceResolution.lean)、[审批到工具体](../experiments/security-catalog/Approval.lean)和[两个系统的凭据视图](../experiments/security-catalog/Credentials.lean)。复现入口为 [P1 调度验证](../experiments/permission-entry/README.md) 和[安全目录验证](../experiments/security-catalog/README.md)。
