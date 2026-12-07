# 固定源码的安全性质

[20 格结果表](../../spec/harness-security.md#固定版本默认本地部署的验证结果)列出每个系统的适用范围。这里给出定理对应的入口和运行方法。模型输入包括任意字符串、凭据列表、会话索引、过滤器以及网关回复顺序；Lean 检查的是每条定理声明中量化的全部输入。

| 定理（HarnessSecurity 命名空间） | 固定源码的观察位置 |
|---|---|
| pi_callable_cases、pi_stock_trust_has_authority、pi_untrusted_project_settings | Pi 的 AgentSession._getCallableTools、resolveProjectTrusted、SettingsManager.loadFromStorage。默认信任策略取自 settings-defaults.ts。 |
| dsh_binding_eligible、dsh_access_has_grant、dsh_hidden_payloads | DSH remote-access 的 sameResource、evaluate 及 session-controller 的 list、search。允许判定保留绑定顺序和条件抛错的提前终止。输出定理只观察 items。 |
| dsh_approval_grants_iff、dsh_approval_correlation、dsh_reply_budget | DSH user-approval 的 request、decide，tools 的 serviceAsk，gateway 的 receiveRemoteEventResult、settleRemoteEvent、cancelRemoteEvent、finishRemoteEvent。审批判定量化正常进入回答分支的输入；回复次数按一个事件的生命周期计算。 |
| dsh_no_permission_update、dsh_inherited_only_if_all、dsh_layer_filter、dsh_child_cannot_approve | DSH applyPermissionEvent、ToolLayer.admits、ToolsService.view 及 captureDelegatedPolicyOverrides、appendDelegatedPolicyOverrides。子任务命题针对播种的初始策略。 |
| dsh_destination、dsh_candidate_kind、dsh_messages_redirect、pi_refresh_route | DSH deepseek-auth 的 candidate、candidates 与 llm-deepseek Messages fetch；Pi openai-chatgpt.ts 的 requestToken、refreshAccessToken。URL 解析成功后的 origin、用户名、密码作为输入。 |
| credential_list_noninterference、dsh_preview_threshold、dsh_short_key_redacted、dsh_masked_middle_private | Pi AuthStorage.list、ReadOnlyAuthStorage.list；DSH LocalCredentialProvider.listRecords、maskCredential。DSH 的公开 key 已由 parseCredentialKey 解析。预览在相同公开分隔符位置下比较 Unicode 码点列表。 |
| pi_branch_noninterference | Pi SessionManager.getBranch。索引对观察范围内的记录一致，范围对 parentId 闭合。用 fuel 对任意有限读取前缀归纳，在终止的祖先链上取足够大的 fuel 即得到整个返回列表。 |
| pi_result_attribution、dsh_result_occurrences、pi_batch_start_order、dsh_batch_start_order | Pi createToolResultMessage、emitToolExecutionEnd、串并行调度；DSH runGroup 的 startCall、commitReady 与 BatchSettlement。槽位序号从开始回填到结果，唯一性以前提列在定理中。 |
| pi_missing_iff_absent、pi_missing_report、dsh_repair_evidence | Pi transform-messages.ts 的 closePendingToolCalls；DSH repair.ts 的 results。观察对象是恢复时读到的记录和生成的报告。 |

### Web Host 动态插件的运行和工具注册

固定版本的 Web 组合装载 Cordis Host runner，standard 和 cordis 预设装载 tool-cordis。对已到达 runner 的模型侧 `run`，`run_routes` 刻画调用 Host 激活服务或发布 Client 运行请求的全部条件。插件归属用运行时的 Agent ID 和插件的 sessionId 比较。所选包必须存在，首次运行、重跑与切换版本各受当前包 ID 约束。Host 正在启动、请求已取消或已有待处理请求都会阻止这次转交。只有 Host 半部的包直接进入激活服务；含 Client 半部的包总是发布请求，是否标记为需要批准取决于该版本或未来版本是否已有授权。定理止于这次转交，后续激活仍可能失败。[运行路由](DynamicTools.lean)

对含 Client 半部的包，`approval_binding` 把页面收到的审批 ID、保存的会话与插件选择、Web 转发的六个参数和 Host 的激活调用连在一起。页面已有相同插件的在途调用时会复用其 Promise。Host 按请求 ID 取回待处理记录，核对插件、包、模式以及最新运行 ID。人工审批路径在调用激活服务前写入该包授权，勾选未来版本时还会写入插件授权。自动路径在对应待处理记录已经获准时保留两项授权。固定源码的状态条件只在自动路径把状态限制为 starting-host 或 client-pending。Host 新建或复用运行时，成功回执中的运行 ID 等于获准尝试的 ID，包 ID 取自已选定义。浏览器随后凭回执读取源码。已证明 define 成功写入的任意有限历史中，按键查到的定义带有相同 ID。若读取时仍是这次运行，加载器收到的会话、插件、包和运行身份都能追溯到这次审批，名称和代码来自读取当时的包记录。[审批与源码读取定理](HostApproval.lean)

差分从原版模型侧 run 创建请求，经过真实页面编排器、Web 转发函数、Host 方法和请求注册表，比较页面发出的调用、Host 交给激活服务的选择及授权写入，再比较真实 activate 和 startFresh 返回的身份以及 Client 加载器收到的字段。测试宿主提供 RPC 的 Agent 解析、Host 代码加载结果及 Client 加载回调。同一组浏览器对照也通过 Web 转发函数调用原版结算方法，检查成功时当前包的更新和待处理请求的清除。传输层在此处提供已经解析的调用参数。[审批链差分](host-approval-compare.cjs)

对于带请求 ID 的答复，Host 先按 ID 查待处理记录，再检查答复所指的运行。通过时，同一 JavaScript 调用栈在第一次 await 之前从注册表取走记录。固定注册表中，对任意两次登记之间的答复、取消和重试顺序，`once_per_registration` 证明最多一次答复能进入结算。`claim_bound` 也允许显式重复登记同一个 ID，把成功认领次数限制在初始登记和后续登记次数之内。成功结算把当时活跃运行的包设为当前包；失败处理只有在命名了同一个运行、它属于该请求且启动方标志允许时才撤销运行。结算认领和开始加载在源码中有不同的时点。认领之后没有重新登记时，同一 ID 无法再进入 Host 启动；认领之前，获准的重试若仍看到同一个已安装的包和运行，会复用已有运行。进程崩溃、回调异常以及跨进程去重不在这条次数定理的范围内。[结算定理](HostSettlement.lean) · [重叠答复源码对照](host-settlement-compare.cjs)

直接运行的五个面板按钮将页面持有的会话、插件、包、模式及 Client 标志传给编排器。定理从已挂载按钮的回调输入开始，Host 独立核对会话归属、包、版本模式及该插件是否还有待处理请求。直接路径只为所选含 Client 代码的版本写授权。若 Host 已发布启动 Promise，会返回已有 Promise。盘点记录和实际运行状态可能在页面等待时变化；直接成功结算要求会话仍拥有插件、答复运行 ID 与 Host 活跃运行一致。差分执行原版 TSX 回调、浏览器编排器、Web 适配器和 Host 方法。React 渲染、操作者身份和网络交付属于这些定理的外部输入。[面板定理](HostPanel.lean) · [面板源码对照](host-panel-compare.cjs)

默认 Web 的 Cordis runner 暴露 12 个普通 RPC 方法。Typert 从固定 TypeScript 包生成严格描述符，提取器将方法名、参数顺序、解码规则和 Agent 查找信息写入 Lean。对这组方法，默认组合中没有为其他角色直接注册可放行的策略。网关模型证明，每次成功进入方法都要求调用连接仍有效且角色为 owner。严格描述符已挂载时，还能把实际调用者追溯到浏览器凭据或 API 凭据对应的连接，并把传给服务的参数追溯到请求。对于 resolveRequestRun，成功结算必须有对应请求，且答复的运行 ID 等于该插件当前的运行 ID，提交的是该运行的包。owner 描述持凭据连接的权限；人的点击意图仍由界面和浏览器环境决定。[网关定理](CordisGateway.lean)

源码对照运行严格描述符和装饰器反射两条路径，核对 12 个反射签名，再比较方法实际收到的参数、拒绝和结算结果。固定描述符将 invoke、resolveInspectQuery、syncInspectManifest 的递归 JsonValue 接到具体 Lean 解码器。提取器核对 Typert 生成的 Zod 分支和数组、记录指回同一递归规则的关系。Lean 对有限 JSON 值逐层解码，数组保持元素顺序，对象仅跳过名为 `__proto__` 的字段，数值沿用仓库的 binary64 舍入和十进制输出模型。对已挂载的严格 invoke，若服务实收的第四个参数是 JSON 值，就能从其值追溯到请求的 args 字段，并证明输出中的各层对象和数字符合上述约束。该定理描述正常执行的有限 JSON 输入；JavaScript 引擎调用栈耗尽属于运行环境边界。反射调用采用单独的源码路径。[递归解码定理](CordisJson.lean) · [服务参数溯源](CordisGateway.lean)

差分使用进程内连接、测试提供的 Agent 查询结果和服务上下文，并实际调用请求结算方法。[描述符提取](cordis-gateway-descriptor.cjs) · [源码对照](cordis-gateway-compare.cjs)

严格 `dynamicCordisRunner/invoke` 的证明继续追到插件处理函数入口。Lean 从同一条 HTTP 请求取回插件 ID、运行 ID、方法名及递归解码后的正文。进入回调要求调用连接具有 owner 权限、该插件当前运行的 ID 相符、此运行的方法表在该名称下保存了实际调用的函数。新运行的方法表从空表开始；按注册和注销顺序重建该表后，还能追溯到本次运行中使用同名、非空字符串和可调用函数的注册。重复注册会替换包装函数，旧注销回调仅在槽位仍指向原包装函数时删除它。[分发与注册定理](CordisInvoke.lean)

浏览器插件通过 `host.call(method, args)` 选择方法和正文。回调从加载对象读取此刻的插件 ID 和运行 ID。缺省正文和显式传入的 `undefined` 均发送为 JSON `null`。在默认严格描述符和普通 JSON 请求下，成功进入处理函数意味着连接具有 owner 权限，而且这两个 ID 与 Host 此刻登记的运行一致。即使页面仍保留旧回调，只要 Host 已移除或换掉该运行，调用就无法进入处理函数。页面单独卸载插件不等于 Host 已撤销运行。[浏览器调用定理](CordisClientCall.lean)

`approved_handler` 将这条调用接到先前审批、启动和读取插件源码的定理。它要求调用时读到的两个 ID 与加载时一致。页面加载与卸载的定理描述单个插件队列中正常完成的一次操作。差分运行实际求值器、页面运行时、RPC 请求编码和 Host 分发。测试提供浏览器加载器、已选定的描述符和进程内 HTTP 连接。[源码提取](extract-cordis-client-call.cjs) · [浏览器调用对照](cordis-client-call-compare.cjs)

源码对照执行 Host 的注册闭包、包装函数、请求分发和注销代码，测试宿主提供代码求值及插件启动回调。HTTP 对照使用进程内 RPC 处理器和已选定的连接。阻塞一个已进入的回调，随后替换注册并撤下该运行，再释放回调，仍可收到原调用的结果。定理在进入回调时判断权限。参数按 JSON 可观察值比较，JavaScript 对象身份、负零符号以及插件内部执行的副作用各有独立语义。[注册与调用对照](cordis-invoke-compare.cjs) · [HTTP 对照](cordis-gateway-compare.cjs)

对通过 guardedPlugin 交给 Host 半部的原始 tools 接口，两种标准读取方式均得到同一个工具视图。其自有方法为 register、schemas 和 get。注册时先检查普通记录和动态工具标记，再使用这次 apply 的上下文交给实际工具服务；额外的注册选项不会转交。`live_registration_origin` 给出任意有限调用和释放历史中仍存活的注册所对应的调用位置、上下文和释放令牌。`other_scopes_preserve_slot` 证明其他作用域的直接工具调用保留这个槽位。`lookup_scoped` 将查询成功返回的元数据追溯到该上下文可见的定义。工具实现的身份可以独立更换。这里的作用域是运行插件的 Host 上下文；用户请求的会话归属另由 run 检查。[工具注册与查询](DynamicTools.lean)

LemmaScript 翻译了源码中的标记、方法名、版本模式、审批标志和名称比较。Lean 手工组合了注册表更新、释放和元数据读取。差分执行固定源码的 run、requireGroup、startHostHalf、guardedPlugin 和工具注册表。测试宿主提供插件调度、Agent 和激活回调，并用 Cordis 的 Context.extend 创建子上下文。定理以字符串工具名和描述、正常返回的属性读取为前提。检查器读取工具对象上的标记；它能证明注册时的标记值。参数快照取自 snapshotJsonValue。定理仅覆盖这些直接接口；Node 虚拟机的隔离性及任意注入服务的行为另计。[源码差分](dynamic-tools-compare.cjs) · [运行请求差分](dynamic-run-compare.cjs)

### JSONL 检查点实际等的是哪个写句柄

默认后端用会话 ID 找写句柄。提交事件时查一次，开始检查点时再查一次。检查点会一直等待第二次查到的那个对象。在同一后端的任意登记、释放和重新打开历史中，Lean 能算出两次查找各自的结果。若它们指向同一个句柄，且顶层工具通过了检查点，则可以在该句柄已同步的批次中定位这次发布的记录。此前即使写过内容完全相同的记录，也能按位置区分。对原生工具审批，同一条定理从会话写句柄的登记接到两条实际日志，证明放行时已成功同步的批次先包含本次询问，随后包含同一审批 ID 的 allowed-once 决定。读句柄的关闭、失败的重复认领，以及其他会话的重新登记均保留当前目标。[写句柄与落盘定理](JournalRoute.lean)

源码对照执行 JSONL 后端的实际监听器、写队列和检查点策略。一组对照从公开的 create、open、close 入口触发写入和关闭的交叠。前一条记录的存储调用已经成功，检查点随后因句柄正在关闭而拒绝，工具体没有进入。重新打开同一会话后，下一条记录由新句柄接收。另有对照直接调度登记表变更，检验等待开始后更换登记不会改变已捕获的对象。测试控制存储响应和定时器。有关断电后持久性的结论沿用文件和目录同步的假设。[源码投影](extract-journal-route.cjs) · [源码差分](journal-route-compare.cjs)

## 复查

使用本仓库的 DSH 子模块和已构建的 LemmaScript 提交 `a3eee9168434d7dec79447e00fcb70d2682d4c0a`，Lean 4.34.0。将 lean 和 lake 加入 PATH，PI_ROOT 指向 Pi 提交 `cf9b1ba2afff889d676cfe76a87357bf5478f171` 的源码根目录。

Pi 的推理与重定向对照使用其锁文件中的 OpenAI SDK 7.59.0、Undici 8.12.4 和 Anthropic SDK 0.129.0。联邦身份对照可用 `PI_ANTHROPIC_ROOT` 指向已安装运行依赖的 Anthropic SDK 包目录。安装 Pi 工作区依赖后可直接复查；独立解包时，将 PI_OPENAI_ROOT 和 PI_UNDICI_ROOT 分别指向含 package.json 的包目录。凭据并发刷新对照还使用 proper-lockfile 4.1.2 及其锁定的依赖，可用 PI_LOCKFILE_ROOT 指向已安装的 proper-lockfile 目录。Pi 编辑对照还会读取锁定的 diff 8.0.4，可通过 PI_DIFF_ROOT 指向该包。检查器验证所用实现和建模源码的内容哈希。

DSH 的 Responses 请求体对照使用 DSH 锁文件中的 `@earendil-works/pi-ai@1.3.0` 和 `openai@7.19.0`。安装 DSH 工作区依赖后，检查器从适配器包解析这两个依赖。单独解包时，把 DSH 的 `upstream/patches/@earendil-works__pi-ai@1.3.0.patch` 应用到 pi-ai 包根目录，再把 `DSH_PI_AI_ROOT` 和 `DSH_OPENAI_ROOT` 指向各自含 `package.json` 的目录。检查器校验被加载的 pi-ai 源文件和 OpenAI 包的 CommonJS 实现。对照在本地替换 Fetch 并记录 POST 正文。

HTTP 路由对照还会加载 DSH 锁文件指定的 Zod 4.6.6。已安装 DSH 工作区依赖时脚本从 connection 包解析它。设置写入对照还会从 config-editor 包解析 YAML 2.9.0。单独准备依赖时，可用 DSH_ZOD_ROOT 和 DSH_YAML_ROOT 分别指定这两个包的目录。使用独立的 Typert 环境时，DSH_TYPERT_PROJECT 指向能解析 TypeScript 6.0.3 和生成器依赖（含 @jridgewell/gen-mapping）的项目目录。

```sh
export LSC_ROOT=/absolute/path/to/built/LemmaScript
export PI_ROOT=/absolute/path/to/pi
./experiments/security-catalog/check.sh
PI_AGENT_LOOP="$PI_ROOT/packages/agent/src/agent-loop.ts" ./experiments/permission-entry/check.sh
```

[文件清单](sources.json)按完整文件 SHA-256 固定两个实现。[提取器](extract.cjs)检查相应的 TypeScript AST，投影条件、返回字段和调用位置，再交给 LemmaScript 生成 Lean 定义。[形式证明](Proofs.lean)直接引用这些定义。脚本编译生成的纯函数、方法及定理，并逐条打印具名规格的公理依赖。随后，编译产物审计从本次构建的每个生产模块读取 Lean 声明表，检查定理和公理的传递依赖。对 LemmaScript 生成的 types 和 def 模块，还检查每个定义和不透明声明的公理依赖，包括没有独立定理的生成模块。允许的基础公理为 propext、Classical.choice 和 Quot.sound。统计包含私有定理和编译器生成的辅助定理。[运行对照](compare.cjs)在内存中执行所列原函数或方法，用合成的注册表、父链、密钥和权限状态对照投影；其通过数单独报告。

目录验证先生成所有 TypeScript 投影，固定清单，由 LemmaScript、独立的函数体翻译器和 Node 对照使用同一组文件。若后续步骤新增或改写投影，验证会失败。随后逐个读取投影的函数签名。对当前 186 个投影文件中的 1,219 个函数，Lean 各检查一条等式：任取该签名建模的参数，可调用的 Velvet 方法都返回 `some (Pure.f …)`。左右两侧按投影签名取相同位置的参数，调换参数、改变返回值或返回失败均须重新通过等式检查。这使引用纯函数的既有定理可用于对应的生成方法。这里的 `number` 沿用投影的 Lean 整数模型；JavaScript 值域及上游调用点到投影的对应关系仍依赖各项模型的前提和源码证据。[等式生成器](../lemmascript-catalog/method-refinements.cjs) · [DSH 与 Pi 的 P1 应用](../permission-entry/MethodPermissions.lean)

同一批投影另走一条翻译路径。前端读取 TypeScript 编译器解析出的函数体，把语句、短路、函数调用、算术和数组操作翻译成带类型的 Lean 表达式。每个函数生成两条定理。第一条证明表达式的求值结果等于 LemmaScript 的纯函数。第二条证明，对任意建模参数，带值域检查的解释器与可调用方法返回相同结果，当且仅当本次求值满足模型的值域条件。1,219 个函数共对应 2,438 条定理。Node 还执行未经插桩的投影，并用插桩副本记录中间算术结果是否越界。Lean 对照 8,272 个域内结果，并检查另外 31 次越界运行返回 `none`。[表达式解释器](../lemmascript-catalog/ProjectionExpr.lean) · [定理生成器](../lemmascript-catalog/projection-semantics.cjs) · [运行对照](../lemmascript-catalog/projection-observations.cjs)

数值按整数解释，检查实际读到的数值以及实际执行的加、减、乘的结果是否落在 JavaScript 安全整数范围内。模型合并正零和负零。字符串由 Unicode 标量构成，长度按 UTF-16 码元计算。数组采用普通稠密数组的值语义。带代理或访问器的对象、稀疏数组、未配对代理码元、任意浮点输入及资源耗尽均超出这个模型。DSH 卸载依赖的扫描按 JavaScript 的 `some` 短路。对任意已有权限状态，解释器判定仍有依赖时，收集步骤保留全部限制并返回空的清理句柄列表。[卸载定理](RestrictionOwner.lean)

上游代码如何抽取为这 186 个投影，仍需分别查看各项源码证据。

循环与外部服务需要额外适配。网关的同步删除和后续查表建模为单个事件的在册状态；单次回调间的并发按 JS 事件循环的先后顺序量化。远端条件回调抽象为缺席、返回或抛错。会话索引读建模为纯查表，保留祖先链的次序。字符串预览的切片和重复按码点列表解释。源码摘要、AST 检查和运行对照只支撑这些对应关系；把 TypeScript 运行的全部行为精化到 Lean 仍是独立的证明义务。网络、文件持久化与操作系统权限也位于这一步之外。

## DSH 和 Pi 凭据列表的完整方法体

三个列表入口直接从固定源码的 TypeScript AST 翻译。翻译器依次处理方法中的检查、局部绑定、读取、字段映射和返回。DSH 对 Map 按迭代顺序取行并解析每个键，在映射成功后调用 `Promise.resolve`。Pi 的只读入口在加载前后检查取消，普通入口等待 `readLatestData`、枚举条目后再检查取消。Lean 同时观察字段名、字段值和顺序、同步抛错或 Promise 拒绝，以及读存储、检查信号和调用 `resolve` 的顺序。[方法体翻译](credential-list-source.cjs) · [解释器](CredentialListIR.lean)

`private_fields` 允许逐项任意替换隐藏字段。给定相同的公开键与类型、枚举顺序、加载器的返回或错误和相同的信号，三个入口的观察结果都相等。`dsh_parsed_store` 从 DSH 已有的文档解析器成功结果推出每个键都可再次解析，并证明真实方法体模型按原顺序返回每条记录的 key 和 kind。`projected_values` 将三个方法成功返回的字段值接回此前按行生成的 LemmaScript 投影。Pi 的加载器在方法边界作为宿主输入，普通对象枚举和原生 Map 的次序由宿主提供。模型假定内建方法未被替换，记录是普通数据对象。[安全定理](CredentialList.lean)

252 次差分对照直接执行三个上游方法，逐次比较完整的观察结果。样本包括空表、多行、整数形态的 Pi 键、DSH 键解析失败、Pi 加载失败、可选信号缺席和先后两次检查时取消。[差分检查](credential-list-compare.cjs)

### Pi 只读凭据加载器

`ReadOnlyAuthStorage.list` 调用的 `load` 已接入同一个列表模型。缓存命中时复用已经校验的对象，文件缺席时缓存空表。首次成功解码后，模型依原枚举顺序检查每个 provider 的 API key、环境变量或 OAuth 字段。字段校验失败时保留首个失败的 provider，缓存保持为空。固定方法的外层控制流采用手工翻译，对象、键和环境变量条件从 TypeScript AST 翻译到表达式解释器，API key 与 OAuth 接受条件复用已有 LemmaScript 定义。[谓词翻译](pi-readonly-source.cjs) · [加载与缓存定理](PiReadonly.lean)

`history_private` 量化任意有限的列表调用序列。每次都可以按对象和字段分别替换字符串的内容，保留凭据行的类型标签、字段类型、对象键与顺序、数值和共享结构。结论包括每次调用的结果、读盘与否及缓存中公开的键与类型。它也覆盖字段校验失败、先前读盘失败后的重试、文件缺席后持续命中空缓存，以及较晚的取消留下成功缓存。`JSON.parse`、文件读错和取消信号是宿主边界，语法错误的原始消息作为输入保留。差分运行使用 Pi 的原装 BOM 处理、JSON 解析和两个上游方法，528 次调用逐次对照这些观察。[上游运行对照](pi-readonly-compare.cjs)

### Pi 可写凭据存储的异步重载

`AuthStorage.list` 先等待 `readLatestData`。文件修订号命中时使用进入方法时的缓存，未命中时共享当前正在进行的重载，或创建新的重载。没有文件路径时，每次调用独立加载。Lean 从固定 AST 取出修订号、对象身份、最后一个读取者及错误回退的条件，手工翻译注册、回调发布、Promise 结算和 finally 清理。`cancel_iff` 证明，只有已登记的读取者离开后该操作已无其他读取者，且当前槽位仍指向该操作，才会中止底层操作。`leave_count` 把登记表的计数与源码的单次递减对应起来。[条件提取](pi-shared-source.cjs) · [重载定理](PiShared.lean)

对于普通数据记录和字符串类型标签，替换凭据私有字段后，`frames_map` 保留每次接入、取消、读取者登记和缓存版本；`history_private` 保留列表观察。两个定理量化任意有限的相应事件历史。读缓存、锁内回调发布和失败处理分开建模，因此可以在等待期间更新缓存。文件后端再次检查锁和信号时，回调可能已发布新数据。若此时失败，有信号的调用方收到错误，无信号的调用方在 catch 执行时读取缓存。若期间没有再次发布，该缓存就是本次刚解码的数据。[文件后端与回退定理](PiSharedLock.lean)

200 项对照执行原装读取、共享重载和列表方法，显式安排两个读取者的取消、旧操作的结算和替代操作的开始。另有 28 项对照在临时文件上执行原装文件后端与重载回调，检查缓存、返回或错误、释放锁的尝试，并比较成功读盘前后的文件内容。文件修订采样、锁库获取与失效通知、JSON 解码结果、Promise 竞争的获胜者及调度仍由宿主提供。读取者数量按精确整数建模。可写入口不执行只读入口的凭据 schema 校验，任意非标准文件的列表输出仍超出字符串标签规格。[并发对照](pi-shared-compare.cjs) · [文件后端对照](pi-shared-lock-compare.cjs)

### Pi 凭据文件的修订号与实例隔离

Pi 的 `AuthStorage.create` 把处理后的路径字符串同时传给文件后端和存储实例。模块把第一个非空路径登记为共享缓存的所有者。以后每次为该路径创建实例时复用同一个缓存，其他路径每次创建实例都分配独立缓存。Lean 对任意有限的构造序列证明，只要两次执行从相同的所有者缓存开始，而且访问所有者路径的请求逐步相同，其他路径的读取结果或错误可以任意改变，所有者每一步看到的缓存都相同。[构造与隔离定理](PiRevision.lean)

`getFileRevision` 从一次 bigint stat 结果取设备号、inode、文件大小、修改时间和状态变更时间。Lean 证明五个整数到字符串的编码是单射，并把缓存命中接到列表的返回值。同步重载成功后才发布数据。对于从空缓存开始的一串同步读取，命中可追溯到最近一次发布的数据与五项元数据。相同元数据能否保证文件字节相同取决于文件系统。路径隔离以构造器收到的字符串为准；文件别名、操作系统提供的 stat 和其他进程的写入仍由宿主决定。[AST 提取](pi-revision-source.cjs) · [缓存来源定理](PiRevision.lean)

423 项差分断言包括大整数编码、同一模块内多个实例的缓存对象身份、同步重载失败后的状态，以及通过公开工厂和固定版本锁库访问临时文件。公开工厂路径包含首次建档、文件 URL、文件修改、解析失败与后续恢复。[源码对照](pi-revision-compare.cjs)

## DSH 会话分叉

`session/fork` 用同一份请求的会话 ID 查权限、读取源会话，并把它写入新会话的 parentSource。显式 atSeq 是包含该事件的截断点。省略时，从最后一个 turn/end 向后保留独立事件，遇到下一轮输入或收件箱边界就停止。`creation_uses_source_prefix` 证明继承区恰好是前 cut+1 个源事件，可共享的持久化前缀还受到源快照中已落盘数量的限制。新种子随后加入带 inherited 标记的边界事件，并根据已复制的历史合成缺失工具结果、步骤结束和回合结束。`recovered_start_has_log_evidence` 证明恢复器保留的每个工具开始序号在已观察事件里都有相同调用 ID 的 tool/call 记录。[分叉定理](Fork.lean)

`fork_source_authorized` 给出普通网关调用的授权来源。`other_sessions_private` 证明固定被请求会话的观察，修改其他会话不会改变创建参数。`explicit_cut_private` 还允许改变源会话截断点之后的事件，但需要固定 cwd、已落盘数量和预设。源码用完整 observation 的投影取得预设。定理假设通过 codec 的请求、有效的事件字段、通过迁移预检，以及正常返回的工作区和预设服务。观察边界是 agents.create 收到的创建请求；磁盘持久化、会话发布和随后的工作区绑定各自可能失败。[源码差分](fork-compare.cjs)

## Pi 原装 write 的文件操作与取消

Pi 在选中原装 `write` 定义后，用进入工具体时的参数解析目标路径。写入上下文给出非空 cwd 时采用它，否则采用工具工厂的 cwd。目录创建请求指向目标的父目录，写请求向该目标提交参数里的内容，编码为 UTF-8。普通调用使用本次请求的工具列表。嵌套调用在分派时重读可调用列表。两条路径上的文件请求均可追到原装 write 的注册定义、同次调用的预处理、校验和钩子决定。嵌套钩子最终拒绝时连建目录请求也不会发出。校验后钩子可修改参数对象，因此定理观察工具体入口的字段值。[文件请求的授权来源](PiStockWrite.lean)

队列用 realpath 的成功结果作为键，识别到路径不存在或某一段不是目录时，回退到绝对路径。对任意长度的登记和释放历史，按同一个键较晚登记的调用能够开始回调时，更早登记的调用都已释放。文件请求使用入队前解析的目标名。队列键相等是串行保证的条件，操作系统仍决定每次打开时该名称实际指向哪个对象。[队列顺序定理](PiWriteQueue.lean)

Pi 默认 `read` 的模型把会话注册表、工具选取、参数校验和钩子决定接到了文件读取。模型调用和嵌套调用各用自己的准入规则。进入原装定义后，先按源码顺序探测路径的不同拼写，选第一个存在的名字；全部探测失败则使用最初的名字。随后的可读权限检查、文件头打开和正文打开都指向选中的路径。文件头在打开得到的句柄上从偏移 0 请求最多 4100 字节，实际读到的前缀参与类型判断。流式文本另外打开一次，在新句柄上查大小；普通非空文件的流末端为该次大小减一。每次成功打开的句柄在这段流程结束时都有对应的关闭请求。[读取路径、句柄与授权定理](PiStockRead.lean)

路径候选顺序和头部上限取自固定 AST，范围和流末端的布尔判断由 LemmaScript 翻译。异步文件操作和失败分支手译为 Lean。114 个差分断言对照上游解析器和工具入口，包括数字路径经校验转为字符串、缺少必填路径、逐次探测结果改变、访问拒绝、取消及文件操作异常。定理覆盖文件请求轨迹。宿主的 Unicode NFD、路径与文件系统响应、对读到前缀的图像判别是参数；两次打开之间的 inode 身份、图像解码和返回的完整内容仍在证明范围外。[差分检查](pi-stock-read-compare.cjs)


写工具依次检查取消、等待建目录、再检查取消、等待写入、最后检查取消。仅在两次文件操作都成功返回且三次检查均通过时生成成功文本，文本使用用户传入的路径拼写。末次检查收到取消时，已提交的文件请求与成功路径完全相同。差分检查通过原装注册表、包装器、工具调度和变更队列运行默认写工具，回读临时目录中的文件，也核对操作拒绝、同键等待及回调抛错后的释放。路径库、Promise 和 Node 文件操作采用明确的宿主语义，保证范围止于文件操作和返回值。[源码对照](pi-stock-write-compare.cjs)

## Pi 默认本地分叉文件

Pi 的 SessionManager.createBranchedSession 从叶子沿 parentId 读到根，再反转为文件顺序。它删除路径中的旧标签记录，重新连接保留的条目，并按源码规则改写 compaction 的 firstKeptEntryId。要写入的新标签来自整个会话解析出的标签表。只有目标 ID 在所选路径内的标签会被写入；路径外产生的标签如果指向路径内条目，也属于该条目的可见数据。[文件定理](PiBranchFile.lean)

对两份源文件，若所选叶子及其祖先索引相同，且指向保留 ID 的标签操作序列相同，固定子会话 ID、时钟、目录、原文件路径和生成标签 ID 的选择，source_files_private 证明两边生成相同的完整 JSON 记录，并作出相同的写盘决定。文件历史中出现 user 或 assistant 消息才会立即写盘。定理适用于任意在给定步数内终止的父链，步数可以任取。差分执行原方法、索引重建和文件重写，用内存文件句柄逐行接收 JSONL。它覆盖写入成功时的内容，文件权限、写入失败和崩溃持久性仍依赖文件系统。[源码差分](pi-branch-compare.cjs)

## DSH 冷恢复

固定版本的 DSH 按当前可见顺序重放消息。成功替换必须引用被移出的每一条消息，区间前后的节点保持原顺序。若区间从首条系统消息开始，只能用一条新的系统消息替换这一条；因此在任意已出现系统首条消息的前缀之后，成功冷恢复仍以系统消息开头。替换事件自身为 `tool/result` 时，目标必须是单条当前工具结果，两份 `data` 除 `message.content` 外逐字段相同。该条件允许其他种类的消息在满足其余规则时覆盖工具结果。[替换与重放定理](SurfaceRewrite.lean) · [冷恢复定理](ColdRestore.lean)

标量判断从固定源码提取并由 LemmaScript 生成 Lean，区间查找、列表替换、JSON 字段处理和历史折叠在 Lean 中翻译。对照程序调用固定源码的 `foldSurface`，比较接受或拒绝以及成功时的全部可见序号。通用节点模型把投影回调结果作为输入。下述固定版本的图片投影模型计算回调结果和派生消息。[源码提取](extract-surface-rewrite.cjs) · [原生对照](surface-rewrite-compare.cjs)

固定格式目录注册 `image/offload`。恢复时，一批目标必须互异，每个目标都须是当前可见的用户消息或工具结果，图片序号非空、严格递增。对每个成功选中的图片，重放保留原有字段并设置 `offloaded: true`；其他内容块、消息身份及未选中的消息保持原样。一批中有任何无效选择，整批失败。连续两次投影以先前已投影的消息为输入。固定实现只计算 `message.content` 第一层的图片序号，嵌套块原样保留。Lean 定理连接了事件准入、被改写的消息、所选图片和冷恢复后的派生消息。这里的输出边界是 `Session.deriveMessages()`，发送给 provider 的请求还有后续转换。[图片投影模型与定理](ImageOffload.lean) · [源码对照](image-offload-compare.cjs) · [冷恢复](ColdRestore.lean)

固定版本 DeepSeek Messages 适配器会把标记为 `offloaded` 的图片位置换成一个文本块。同一个附件 ID 可以有多次出现；在通过准入且读取成功的请求中，只要另有一次保留，适配器仍会读取该附件。读取使用首个保留位置的引用，每个 ID 最多读取一次，预算和 Files 诊断则逐次计算。已选中的位置只产生占位文本；该文本可以带附件身份、名称和可用的只读路径。成功序列化产生的每个图片源都来自保留的引用：Files 模式写入文件 ID，内联模式写入对应请求版本的媒体类型和 Base64 字节。组合定理 `restored_file_credential` 把恢复后请求中的 Files ID 追溯到保留的引用、本次请求的凭据范围和对应版本的上传索引记录。[读取与序列化定理](ImageRequest.lean)

原生对照从 `Session.fromRestore` 的消息出发，调用固定源码的 `prepareImages`、`prepareFileIds` 和 `serialize`，并在适配器的 Fetch 边界截获 POST 请求体。它覆盖同 ID 不同名称、非 ASCII 字符和孤立代理项、用户与工具结果合并、读取失败、预算超限、Files 回退和扩展处理。定理观察媒体来源和扩展合并前已存在的正文键；扩展字段定理以贡献者返回时的基准对象为输入。附件读取和远端文件 ID 是服务结果，预算规格针对通过配置校验的正整数步长及可精确表示的总量。[源码提取](extract-image-request.cjs) · [原生对照](image-request-compare.cjs)

DSH 的 `llm-pi-ai` 适配器先检查模型是否支持图片、附件服务是否可用。即使所有图片都已标记为省略，这两个检查仍会执行。通过检查后，只读取保留的图片。每个 ID 的首次保留位置决定读取顺序，末次保留位置决定交给附件服务的引用。一次读取返回的 Promise 被拒绝时，后面的读取仍可能已经发起。成功交给 Pi SDK 的用户消息和工具结果中，每个图片块的媒体类型和 Base64 字节都可追溯到对应读取。对照使用实际的会话恢复与适配器，在 `streamSimple` 入口记录消息，附件服务使用测试替身。[Lean 定理](PiImageContext.lean) · [源码提取](extract-pi-image-context.cjs) · [原生对照](pi-image-context-compare.cjs)

在 OpenAI Responses 路由，模型继续计算普通用户消息的 `content` 以及普通和自定义工具结果的 `output` 中的图片项。LemmaScript 翻译工具结果的角色判定、图片项标签、细节级别和数据 URL 构造。Lean 翻译列表遍历、工具结果的图片收集和字段来源。`restored_request_field` 把这些位置中的每次图片出现追溯到恢复后实际选用的附件和返回字节。`sampling_precedence` 描述采样配置中同名 `input` 键的覆盖顺序，`ordinary_input_preserved` 给出构造好的输入保持原值的条件。固定会话、配置、路径解析和本次选中引用的读取结果后，改变其他附件的读取结果，成功或失败、全部投影出的用户消息和工具结果以及常规图片字段均保持相同。参见 `unselected_replies_private` 和 `unselected_wire_private`。图片定理针对常规编码分支。助理回放携带的原始 JSON、外部回调改写正文和传输观察器改写 JSON 都在这条定理的范围之外。原生对照把 DSH 产生的上下文交给固定版 provider，并在 OpenAI 客户端的 Fetch 入口读取正文。[模型与定理](DshResponsesImages.lean) · [固定版本与 HTTP 对照](dsh-responses-wire.cjs)

固定的 pi-ai 1.3.0 安装目录中有 7 个 provider 的 132 个聊天模型原生使用 `openai-responses`。对没有协议或模型覆盖、按原装目录解析的这些条目，`stock_input_preserved` 证明普通 Responses 编码器构造的整个 `input` 在两次采样参数合并和 `onPayload` 回调阶段保持原值。定理对任意已构造的 JSON 输入和任意两次有效思考级别成立。DSH 构造调用参数的字段从源码 AST 提取后交给 LemmaScript。Lean 同时检查固定目录的普通采样映射和所有按思考级别的映射。源码对照使用 DSH 的 `resolveRouteModels`、`buildProvider` 和 `createModels`，提供虚构的本地 API key，逐个记录实际分派至协议的参数，再使用这组参数在本地 Fetch 核对 POST 正文。端点和传输在对照中替换。该性质从已经构造好的 `input` 开始，消息回放内容的授权来源仍由各自的来源定理处理。[请求参数与输入保持定理](DshResponsesOptions.lean) · [目录与分派对照](dsh-responses-options.cjs)

DSH 为 `anthropic-messages` 保存请求前缀摘要。下一次请求会重新计算系统提示、工具列表以及每条实际发送消息构成的摘要链。对于同协议助理消息，摘要缺失或不同会移除带签名或标记为 `redacted` 的思考块，保留普通思考、文本和工具调用的顺序。手动思考有一个例外。如果历史以一条助理消息及紧随其后的一条或多条工具结果结束，该助理消息保留原样。固定源码按角色判断这段后缀。其他协议直接交回原上下文。`bound_history_survival` 给出单条已签思考在其实际历史位置上得以保留的充要条件。`stale_payload_private` 证明两条消息都需过滤、且过滤后的字段相同时，从该位置开始的发送内容、后续过滤决定及最终摘要相同。计数通知按发生过滤的消息数计算。摘要表按原消息对象身份查询。原生对照还把一次请求完成时记录的回放元数据写入下一次恢复的会话事件，经 `Session.fromRestore` 和真实适配器一路检查到 SDK 入口及新的完成事件。Lean 的哈希函数是参数，原生对照用 Node SHA-256 核对实际输入与结果，含 JSON 字段顺序、Unicode 和空值。该性质判断摘要相等性，签名真实性和上游授权另需证据。[前缀绑定定理](DshThinkingPrefix.lean) · [适配器、回放和摘要对照](dsh-thinking-prefix.cjs)

恢复助理消息时，`DshReplayEnvelope.lean` 的 `native_iff` 给出回放记录被接纳的充要条件。`join_position` 证明逐位置配对，`native_payload_independent` 证明改变可接纳的回放附加字段不会改变正文或工具调用参数。`failed_state_erased` 证明同一正文上的不同无效回放记录产生相同的回退消息，且不会登记摘要。回退时遇到不支持的图片块可能没有输出消息。`restored_signature_iff` 把对象身份、摘要登记与下一次发送时的签名保留条件串起来。标量判断由 LemmaScript 转译，字段表和块构造从固定 TypeScript 的 AST 提取。模型将 JavaScript 字符串转换的正常返回值及 JSON 解析结果作为参数。差分检查通过实际恢复和适配器入口核对消息、降级通知和摘要归属。

从上一次请求向前追溯，`DshReplayWriter.lean` 的 `sent_digest` 把摘要写成对实际发送消息的有序折叠。`pruning_preserves_admission` 证明按 token 上限裁掉工具调用时，对齐的元数据仍可导入。`journal_registration_iff` 给出在已成功追加事件的前提下，恢复的新对象取得特定请求摘要的充要条件。`roundtrip_signature_iff` 把它与下一次请求中的签名保留条件连起来。定理从按首次出现顺序组装出的块、已经锁存的工具参数错误、结束原因、重复调用判断及中断正文开始，哈希函数作为参数。写入器的字段和来源取自 TypeScript AST，参数错误和块保留判断由 LemmaScript 转译。差分检查运行原版 step、组装器、Session.append 和恢复器，用普通 JSONL 和 Zstandard 日志分别做真实写入和重开，再对比下一次 SDK 收到的消息。检查也分别读取消息回放字段与原始 finish 记录。

流组装由 `DshBlockAssembly.lean` 接入前一段的写入证明。`slot_history` 把任一索引的状态还原为只折叠该索引的片段，`closed_stable` 量化关闭后的任意后缀。`interrupted_noninterference` 比较两次执行的完整中断正文。`chunk_registration_iff` 直接从实际片段折叠计算完成正文、中断正文、重复调用、结束原因和最后一次 finish 携带的回放；`producer_chunk_registration` 将最后这份元数据与原请求的摘要联系起来。对原版适配器交付的 done 结束块，`sdk_finish_registration` 直接从追加该块的流推出登记条件。`interrupt_projection` 证明完整组装成功时，中断正文精确等于从完整正文按原顺序筛选出的可见块。输入为原版流累积器已接纳的有类型片段，索引采用 JavaScript 数字的字符串表示。中断的可见性判断先还原 UTF-16 码元再按 JavaScript 空白字符分类。未关闭的未知块会让完整组装失败，即使中断正文能够单独读取。独立差分检查对每个前缀调用原版组装器，然后在真实写盘重开测试中从当次交付的块重新计算恢复输入。

SDK 事件层由 `DshSdkEvents.lean` 接入流组装。每个索引的工具增量取最近一次同索引开始事件登记的 ID 和名称。错误只在第一次工具结束失败时锁存。`read_agrees` 对任意读取次数证明，按需读取给出的片段等于完整生成器输出的对应前缀，并区分主动关闭、正常返回和下一次读取时抛错。`bad_arguments_no_tool_message` 约束已提交的工具调用，`interrupted_tool_private` 比较只替换工具数据的两条 SDK 历史在任意交付位置的中断正文。`sdk_registration` 将成功流接到 SDK 请求摘要、会话写入和恢复对象。结束原因的记录字段、错误分类优先级和溢出模式表来自固定版本源码，标量判断通过 LemmaScript 转译。正则匹配取 JavaScript 引擎的结果，窗口运算使用 binary64。输入限于有类型、可正常读取的 SDK 事件及合法的 JSON 工具参数。差分检查核对每次读取的片段、消费的事件数、关闭或异常结果及中断正文，写盘用例从实际 SDK 事件重新计算恢复输入。

`DshSdkDispatch.lean` 把 SDK 事件接入批次准备和权限入口。工具种类与截断判断由 LemmaScript 翻译，列表过滤与异步边界用 Lean 描述。差分检查运行固定源码中的 `ReactLoopAgent.step`、`ToolsService.execute`、批次调度和原生工具管线。选择器使用固定的提供方，权限回调按参数决定放行，工具正文记录实际收到的 ID、名称和参数。检查涵盖重复 ID、同名工具次序交换、重复结束事件、增量参数、取消、消息追加失败、结束通知抛错和配置读取失败。

一次已登记的 Web 询问使用 `sdk_ask_iff` 和 `sdk_ask_once`。前者指出进入工具正文所需的那条答复、答复到达前仍可回答的客户端、正确的批次位置和该位置解析出的参数；后者限定同一次登记至多放行一次。`sdk_web_stream_owner` 从结果 RPC 给的公开客户端 ID 查找实际订阅对象，证明答复来自该对象所属的 Peer，且最初投递时它有答复资格。这个组合定理覆盖客户端表在询问期间固定的情况。差分用原版事件流订阅、网关、审批服务和工具管线运行，检查先后答复、弃权、重复答复、事件 ID 重用、守卫拒绝、会话审批记录和实际参数。

`DshLiveApproval.lean` 将 `EventFeed.subscribe` 的 UUID 选择、订阅角色与 `Replies.step` 的单次消费组合到同一条 SDK 工具调用上。Lean 手工描述 Map/Set 的同步变更，用新编号表示新建的流对象；源码提取器检查注册、补发和清理分支。`deliveries_current` 约束每一步仍可回答的对象，`redeliver_after_last_disconnect` 与 `last_next_closes` 分别刻画最后一条流断开和主动放弃回答的后果。差分运行原版迭代器的订阅和退出、真实网关回复处理和原生工具管线，逐步核对客户端表、等待状态和最终工具参数。

对 SDK 流中请求审批的原生工具调用，`sdk_approval_receipts` 同时定位 SDK 批次中的调用位置、收到本次事件并以 owner 身份回复的连接、执行时对应的会话写句柄。写句柄在这段调用期间持续登记且顶层检查点放行时，重新打开同一份日志可在确定的两个位置分别读到本次询问和决定。询问保留实际工具名和调用 ID，决定保留相同的审批 UUID 与 `allowed-once`。该读回结论以会话文件身份相符、行格式有效、编解码器维持批次内容及文件系统兑现同步为前提。多个连接断开、重连或重复回答的处理沿用原有单次审批定理。[SDK 审批与读回](SdkJournal.lean)

默认 JSONL 服务已挂载时，AgentLoop 的 create、createAgent 和 resume 三个入口都会先取得写句柄。新建和派生会话等待 create 完成，恢复则先以 write 模式打开。它们把取得的句柄交给同一个初始化方法，在会话进入登记表前等待已有日志的尾部补写。对于这次初始化，只有认领占位时走不到会话发布。已经成功发布、后续登记操作仍保留这个写句柄时，`sdk_readback_after_publication` 从启动过程推导读回审批记录所用的句柄。生命周期差分覆盖存储等待、重复认领、取消、补写失败及发布回调失败。源码投影只记录正向路径上已经成功的阶段，清理后的登记状态另行判断。[从启动到审批读回](WriterPublication.lean) · [生命周期源码对照](writer-publication-compare.cjs)

差分运行真实的 SessionStore、JSONL 登记表、写句柄、检查点策略和 POSIX 写入，并从临时文件冷读。测试环境提供事件回调的枚举、单进程写锁和定时器调度。一个用例让同 ID 的写打开请求停在存储查询上，此时登记表只有占位，工具可以进入，磁盘上还没有该会话文件。另一个用例让其他刷新监听器失败，此时即使 JSONL 批次已写出，工具也不会进入。同 ID 的新会话进入后，旧会话对象不能通过检查点。[SDK 与存储对照](sdk-journal-fixture.cjs) · [SDK 流与 Web 回复对照](dsh-replay-writer-compare.cjs)

普通会话的冷恢复沿请求 ID 打开写句柄。模型先检查观察到的会话 ID、工作目录、投影是否就绪，以及观察或已发布的会话是否由子 agent 管理。准备成功时，磁盘头也必须匹配目标 ID。固定该会话的输入、服务结果和时钟，改变其他会话的内容不会改变打开的句柄、追加记录或准备出的历史。[冷恢复定理](ColdRestore.lean)

冷恢复会在补写修复事件后检查继承前缀。会话头的 `isSeeded` 为假时，只能继承零条，任何会话声明的继承条数都不能超过修复后的日志长度。如果分界处有继承标记，其后不能再有继承标记。源码只在分界处已经有标记时才做最后一项检查。比较表达式由固定版本构造函数提取，经 LemmaScript 生成 Lean；数组取值和后缀扫描用 Lean 列表建模。差分运行 V4 的 `Session.fromRestore`，包含修复后长度才够、重复标记、分界处没有标记而后面有标记的情况。[继承边界定理](ColdRestore.lean)

对固定 V4，`issue_zero_iff` 给出会话头字段检查通过的充要条件。它覆盖记录形状及原型、旧字段 `seedLength` 的自有属性、版本、目标 ID、创建时间、工作目录、父会话、继承标志、来源、委派深度与预设名。数字按 JavaScript 已表示的值判断，安全整数上界是 2⁵³−1，目录按 POSIX 判断。对于含孤立代理项的 JavaScript 字符串，每个 UTF-16 码元分别嵌入 Lean 字符串，定理证明该嵌入保持身份相等和斜杠识别。冷恢复在补写修复记录后克隆磁盘头，将克隆后稳定、可冻结的数据记录传给构造函数；直接调用构造函数时则检查传入对象的原型。无效会话头阻止准备成功，此前已追加的修复记录会保留。该字段定理从稳定的数据记录开始；克隆、冻结和带副作用的对象访问仍是运行时边界。可见节点顺序由 `SurfaceRewrite.runFrom` 计算。选择固定图片投影时，Lean 从修复后的日志计算回调结果；自定义注册表使用 `surface.projection`，其余构造和存储准备失败由 `remainingPrepareOK` 表示。差分使用固定源码的 `SessionStore.prepare`、`enter`、`announce` 及真实 V4 构造函数。[字段定理](RestoreHeader.lean) · [恢复定理](ColdRestore.lean) · [原生输入对照](restore-header-compare.cjs)

工具变更跨越两条记录。恢复后，只要系统、开发者、用户、助手或工具结果消息的内容里有 `tool-addition`，它就必须属于开发者消息，工具名非空，块里没有内联的 `tool` 定义。它的 `headerSeq` 必须指向同一份返回历史中更早的 `request/header`。被引用头中恰有一个同名工具，其描述是字符串、参数是对象，可选的 `deferLoading` 在出现时必须为真。该定义也等于工具历史投影按名字查找的结果。这里证明的是历史声明的出处；运行工具时的授权另由权限规则决定。[恢复定理](ColdRestore.lean) · [定义选择与角色约束](ToolRecord.lean)

差分覆盖两个同名但描述不同的历史定义、重复声明、移除、内联定义、角色与来源不匹配、工具调用 ID 不匹配，以及负零引用。负零信息在输入中按事件位置单独保留；其余字段读取已物化的 JSON。真实的 `Session.toolHistory()` 在切换引用位置时分别返回两个工具定义。消息表面的替换及投影转换还需要独立检查。[源码提取](extract-tool-record.cjs) · [原生对照](tool-record-compare.cjs)

对于固定 V4 已物化的 JSON 事件，恢复检查外层字段名、字符串类型标记、必需的 `data`、时间戳和可选的 `ignorable`。序号必须等于当前零基位置，时间戳允许负安全整数。序号、助手结算的 `turn`、`step` 均拒绝负零，输入按位置保留这三处 JavaScript 数值的符号。助手结算还要求 `stream` 为数组；这里没有检查每个流片段的语义。对任意成功恢复的历史，每条已存事件和修复补写事件均通过这些检查。给定安全整数时钟及 JavaScript 数组可表示的长度，序号和时间的结论也覆盖本次恢复新生成的末尾标记。[事件格式](SeedEvent.lean) · [返回历史](ColdRestore.lean)

请求头需要非空的 provider 与 model，检查变更原因、`startsSeries`、可选的 `reasoningEffort`，以及 `adapterDefaults` 中的键、标记值和配置项是否存在。源码只在 `tools` 确实是数组时拒绝空数组；对默认的 `maxTokens`，此处仅检查配置项存在。测试直接调用 `Session.fromRestore` 并通过冷恢复入口对照日志修复及发布，覆盖非规范序号、不允许的外层键、默认标记、请求头和助手结算。合法输入域为稳定、已物化的 JSON 记录；继承的可枚举属性、宿主对象及磁盘解码过程另行处理。[源码条件](extract-seed-event.cjs) · [差分](seed-event-compare.cjs)

源码先关闭中断的回合，再准备会话。修复器按历史补充缺失工具结果，取消未决审批，恢复已取走但尚未消费的收件箱消息，并写入步骤或回合结束。原日志已有完整收尾时无需修复。对于任意成功计算的修复序列，将它完整追加回日志，再次计算修复必然得到空列表。构造会话还可能追加一个独立的 session/end-seed 标记。后续准备失败时，先前的修复可能已经写入。[修复与准备的定理](ColdRestore.lean)

差分检查调用固定版本的 resumeObserved、resumeWith、Session.fromRestore 及 appendUnstoredSuffix，与模型逐项对照写句柄、追加批次、初始化前的完整事件和继承边界。输入采用符合记录格式的事件；收件箱拼接下标为非负整数。差分运行真实的事件格式和消息状态转换校验，使用内存存储句柄和固定时钟。定理覆盖到交给初始化器的快照。写入中途再次崩溃、文件系统持久性与初始化后的发布可见性仍是独立问题。[源码差分](cold-compare.cjs)

## Pi 的本地会话导出

交互命令 `/export` 默认写 HTML。参数解析后，只有区分大小写的 `.jsonl` 后缀选择 JSONL。两种格式对同一棵会话树有不同的可见范围。

- **JSONL** 写一个新头，包含当前会话 ID、cwd、版本及本次导出时间。其余行从当前叶子沿父指针回溯，以从根到叶的顺序写出，保留每行字段并重设 parentId。对任意终止的回溯，固定这个头及路径上每次查到的行，路径外的记录可以任意变化，导出的 JSON 行序列保持一致。重复 ID 以当前索引选中的记录为准。
- **HTML** 读取首个会话头，把所有非头记录完整放进页面的 session-data，保留文件顺序、重复记录和兄弟分支。改变非头记录序列一定会改变解码后的数据，即使当前叶子及全部祖先均相同。页面还可包含当前系统提示、工具声明的 name、description、parameters，以及渲染器已生成的内容。上述字段若已含敏感文本，会随该字段导出。

[Lean 定理](PiExport.lean)中的 `export_scope_by_format` 连接交互命令与两种输出，`jsonl_content_iff` 给出 JSONL 行序列，`html_entries` 和 `html_prompt` 给出页面内相应字段的完整值。文件须写出成功，JSONL 会话行须是带字符串 ID 的可序列化对象，祖先遍历须结束。比较的是解析后的 JSON；成员顺序、HTML 样式字节、文件权限、写入后持久性分别属于其他观察。宿主文件系统和可选渲染器在这里以本次响应为输入。

[源码投影](extract-pi-export.cjs)从固定 AST 提取头字段、工具声明字段、后缀以及识别头与普通记录的谓词，两个谓词由 LemmaScript 翻译。[112 个差分断言](pi-export-compare.cjs)运行 Pi 的命令处理器、会话管理器方法、序列化和 HTML 生成代码，回读临时文件中每条 JSONL 记录或解码页面内嵌数据。覆盖引号、Unicode 空白、同 ID 多条记录、缺失父记录、分支外内容变化和无磁盘会话；额外渲染输出使用受控回调。

## Pi 内置 edit 的写入内容与成功回执

从普通调用或嵌套调用观察到原装 edit 的文件请求，便能定位当次选中的注册定义、通过校验的参数对象，以及本次文件队列已放行的键。访问检查、读取和写入均使用进入队列前解析的目标。最终钩子拒绝后，连访问检查也不会发出。路径在工具体入口读取，编辑数组在文件读取之后匹配，两者的读取时刻不同。定理使用宿主给出的当前目录、路径解析、队列进度、文件字节解码和 diff 返回状态。观察点止于向文件接口发出的请求。[权限与路径定理](PiEditAuthority.lean)

源码对照运行原装注册表、调度、文件队列和编辑工具，在临时文件上记录访问、读取、写入及其顺序。覆盖拒绝、途中取消、操作失败、钩子改写、路径解析后参数对象再次变化以及无匹配编辑。逐项对比的内容包括实际交付的路径与写入文本。[文件请求对照](pi-edit-authority-compare.cjs)

Pi 先将文件文本的换行统一为 LF，在这个视图上匹配编辑并计算展示差异。写文件时它会保留开头剥离的 BOM，并在原文上拼接替换。对按顺序排列、互不重叠、位于文本内且插入文本已统一换行的替换表，Lean 证明了一个等式：将交给写文件函数的正文再统一为 LF，恰好等于传给差异生成器的新文本。定理覆盖任意多个替换，以 JavaScript 的 UTF-16 码元计数。原文的 CRLF 占两个位置但只对应一个匹配位置；编辑在拼接处新造成 CR 后紧跟 LF 时，源代码会补一个 LF，保持两个独立的换行。每个保留片段在拼接结果中连续出现。模糊匹配可能扩大到整行，片段边界以最终替换表为准。[拼接定理](PiEditSplice.lean)

当原装编辑工具返回成功文案时，本次调用已向解析后的路径提交带原 BOM 的上述文本，等待写操作正常返回，并通过最后一次取消检查。文案中的数量取自提交的编辑数，多个编辑可以归入同一个实际替换区间。写操作返回后才观察到取消时，已提交的写请求仍在，工具不会生成成功回执。证明从差异计算完成时开始，结论针对传入 Node 的字符串；孤立代理项在随后 UTF-8 编码时可能被替换。补丁字符串格式和断电持久性分别需要证明。

匹配器先把每个编辑的换行统一为 LF，再尝试精确匹配。只要有一项需要模糊匹配，整批就在同一个模糊化的文件上重新定位。每个被接受的区间都能追溯到一项输入，位置是对应查找空间的最左命中。重复检查采用 JavaScript 字符串 split 的非重叠计数。进入模糊分支后，程序按行扩大范围，同一行上的多项编辑可以合并。Lean 证明分组保持全部已排序匹配的顺序和数量，最终写入的各个区间有序且在原文范围内。因此，成功回执定理可以从用户提交的编辑和文件内容开始，不必另行假设最终替换区间合法。Unicode NFKC 由宿主提供；组合定理要求它对本次已统一换行的文件不产生 CR。其余模糊化步骤（逐行去尾空白、标点及空格映射）已建模。[匹配到回执定理](PiEditMatch.lean)

[匹配差分](pi-edit-match-compare.cjs)比较接受或拒绝、排序后的原始匹配、扩行后的有效区间、最终差异输入、写请求和文案。离线夹具只为 Lean 提供 ICU 的 NFKC 结果。成功场景同时执行未插桩的源码和记录排序结果的源码，并核对两者输出。

[源码对照](pi-edit-splice-compare.cjs)执行固定版本的匹配、拼接、差异生成、写入队列和工具定义，在临时文件中记录实际写入参数、磁盘字节及回执。本项依赖 Pi 锁定的 diff 8.0.4；独立解包时用 `PI_DIFF_ROOT` 指向包根目录，已安装 Pi 依赖时自动解析。语义提取检查调用次序，间隔重叠和拼接换行守卫交给 LemmaScript 翻译。[提取程序](extract-pi-edit-splice.cjs)

## Pi 分享会话时的接收方和内容

在固定版本的交互处理器中，匹配 `/share` 后直接进入分享流程。默认目的地是 `auto`。Pi 先把活动分支写成临时 JSONL，末尾追加一条 `pi.share` 记录，含当前系统提示和工具名称、描述、参数结构。末条的 parentId 取回溯路径最后一条的 ID，空路径时为 null。

- **Radius** 可用时，Pi 优先采用 Radius 的非空 API key，其次从第一个不区分大小写匹配 Authorization 的头取 Bearer 值。首次 fetch 是发往固定 Radius artifacts 地址的 POST，可见性参数为 organization。正文来自上传前对临时 JSONL 的再次读取，长度头来自这次读取的字节数。如果临时文件保留原来的字节，解出的正文恰好是当前祖先路径加分享元数据。同样的文件和公开输入下，更换有效 token 只影响首次请求的 Authorization 头。
- **Gist** 在默认设置下，要求缺少 Radius provider 或取凭据正常返回且没有可用值，随后 GitHub CLI 的登录检查和 HTML 导出均须通过。Pi 重新导出当时的整个会话，为 `gh gist create --public=false` 提供 HTML 路径。兄弟分支以及第一次导出后新增的非头记录都可以出现在该页面。显式选 gist 会跳过 Radius。显式选 radius 时不回退。Radius 凭据查询抛错、已认证路径请求失败或上传期间取消均不会触发 Gist 交付。

[路由、凭据和内容定理](PiShare.lean)观察每次命令交给 fetch 的首个请求，以及启动 gh 时传入的参数和此前导出的页面。服务端最终访问控制、重定向后的实际接收方、外部进程随后打开文件时的内容和远端是否已经保存各有独立的证明义务。[差分验证](pi-share-compare.cjs)运行固定源码的命令入口、分享流程、凭据提取、会话序列化和 HTML 导出，读取临时文件；网络、进程和认证回调使用本地夹具。覆盖不同可用性、请求失败、取消、两次导出之间的会话变化，以及写后读回不同字节。

Radius 的证明现在接到了固定版本 Undici 的请求分派。在原装 CLI 使用该 Fetch、首个请求进入分派且后续回复通过 Fetch 的各项检查时，每一跳只要仍含 Authorization，就与 `https://radius.pi.dev` 同源，头值可追溯到这次分享解析出的凭据。携带会话正文的目标序列由初始地址、状态码、解析后的地址和重定向上限决定。对给定的允许目标集合，定理给出了所有正文分派均获准的充要条件。临时文件从写到读保持相同时，这些分派携带相同的活动分支和附加元数据。[逐跳定理](PiShareTransport.lean)

[传输差分](pi-share-transport-compare.cjs)让分享命令的 Fetch 经过锁定版本的 Undici 到达离线 MockAgent，逐跳检查地址、方法、认证头和正文原始字节，包括凭据轮换、无效头、方法重写、缺少下一地址和重定向上限。代理、TLS 对端和服务端最终访问控制仍是外部条件。

## DSH 设置页怎样确认密钥写入

Models 页提交设置或删除密钥的请求。成功响应没有业务值，失败时页面接收错误消息。在参数已通过入口类型检查、引用名相同、两个密钥同为空或同为非空、提供者状态和可见错误消息相同的条件下，替换密钥保持 HTTP 响应字节和 Models 页得到的消息相同。提供者抛出的错误消息会原样传入响应，错误的内部 cause 不进入响应。定理中的字符串取 Lean String 可表示的 Unicode 值。[控制器与响应定理](CredentialRpc.lean)

Web Search 页保存单个有效密钥草稿时，会等待写请求结束，再查询保存开始时选定的引用。表单清除草稿的条件是写调用正常返回、读调用成功返回视图、读完成时页面仍存活，并且该引用的 configured 为真。写请求返回的 ok 可以为假。固定本地提供者会在托管文件、进程环境或 dotenv 有值时报告已配置。即使只有旧环境密钥可用，表单也能清除草稿。并发的较新读取可以阻止旧结果更新徽标，旧结果仍可能用于确认这次表单。范围为一次进入执行阶段的单密钥保存。[表单与读回定理](CredentialRpc.lean)

[源码差分](credential-rpc-compare.cjs)经过 DSH 反射式网关、内存 Fetch 和浏览器 RPC 检查写响应，再用真实表单、设置卡片和本地提供者的 describe 核对清除草稿的条件。文件写入的成败由夹具提供。独立的[文件发布证明](SecretFile.lean)分析写入过程。两处读取守卫经 LemmaScript 翻译，其余步骤使用显式 Lean 模型。[源码提取](extract-credential-rpc.cjs)

## DSH 本地凭据文件的创建、替换与确认

默认本地凭据提供者有四处发布整个 YAML 文档：设置或删除引用密钥、修改结构化记录、删除结构化记录，以及迁移旧的平面格式。每处都在同一目标的写锁回调内调用原子替换函数。所有站点要求创建目录时使用 0700，临时文件使用 0600 和 `wx`。临时路径由目标名、六个随机字节的十二位小写十六进制表示和 `.tmp` 拼成。POSIX umask 可再收紧这些权限；已有目录的权限、Windows ACL 及底层文件系统的实际行为属于宿主边界。

[权限与发布定理](SecretFile.lean)覆盖成功路径和创建后失败的路径。文件内容始终交给同一排他创建请求。只有完整写调用返回后才请求把该临时文件重命名到配置的目标。Windows 对指定的三个临时错误最多重试八次，重试保留同一文件和目的地。最终失败时请求清理临时文件；清理自身也可能失败。该次变更发出通知（迁移时为日志调用），意味着其替换操作已经返回成功。写锁在 finally 中删除，故删除失败可以让调用被拒绝，此时文件仍可能已经发布。固定操作种类、写入前提及宿主应答，更换成功渲染的秘密文档，只改变排他写请求的内容参数；路径、请求权限、重试、清理、通知及确认均保持相同。该观察不包含文件大小和耗时。之前在重新读取磁盘时发现外部变化，也可能单独发通知。这里的发布指 rename 返回成功；掉电后持久性另需文件系统证据。

[源码投影](extract-secret-file.cjs)枚举固定提供者中所有原子写调用，提取权限、文件名片段、重试限制和排他创建标志。可翻译的跳过条件、错误类别和延迟计算交给 LemmaScript。[离线对照](secret-file-compare.cjs)运行上游提供者、YAML 解析与渲染、无竞争写锁及替换函数。64 次变更在临时目录里观测创建参数、实际文件内容、重命名顺序和通知，覆盖部分写入、清理失败、解锁失败、Windows 错误响应及空操作；另逐个核对 256 种字节的十六进制编码。定理以渲染器给出的 YAML 为输入，未覆盖 YAML 库的通用正确性或锁竞争接管。

## DSH 的 ZIP 会话导出

浏览器 ZIP 导出在 URL 参数省略 `includeDescendants` 或取值为 `false` 时，只选取请求中的根会话。即使其他会话的存在性、父子关系、全部日志或未引用附件发生变化，固定根日志和它引用的对象，各逻辑归档条目仍相同。这个默认部署结论由 `root_only_archive_private` 给出。[组合定理](ZipAttachments.lean)

显式传 `true` 后，导出器先给出根日志，再按谱系顺序读取后代。源码从记录的 parentSession 建立子表，各组按创建时间和 ID 排序。Lean 在一个有限队列中表达建树与遍历的组合，保留同级次序、先访问子树、跳过已经访问的 ID 三项行为。终止度量是待访问 ID 数与尚未展开的记录数之和。`walk_once` 证明没有重复访问；`walk_stays_inside` 证明所读 ID 均在包含根且对子边闭合的范围内；`walk_noninterference` 证明只要范围内的有序子表相同，范围外记录不能改变访问顺序。失去某个后代日志时，已经给出的前缀仍在，后续附件阶段不会开始。[日志选择与读取定理](ZipExport.lean)

附件部分按固定源码所用的事件字段抽取引用，同一键的最后一个引用覆盖原值，保留第一次插入的位置。图片先于文件。可忽略的读取错误进入缺失清单；清单中的错误消息也是可观察值。`archive_noninterference` 把会话选择、日志、引用、附件读取组合起来，比较有序条目、缺失清单所用数据及对象读取序列。另一份存储只须在选中日志实际引用的对象上给出同样的结果。声明中的条件包括同一根、对应日志读取点，以及请求后代时谱系查询成功且范围内的子表次序相同。查询本身会枚举元数据并检查祖先，查询失败和耗时可能受到其他记录影响。[附件定理](ZipAttachments.lean)

URL 标志及事件字段分类经 AST 提取并用 LemmaScript 生成。异步生成器、遍历与两个有序 Map 手工翻译。定理把 JSON 解码、JavaScript 字符串转换、排序比较、路径生成以及存储读取结果列作参数，覆盖正常读取和源码接受的缺失对象。中途取消、文件流已经输出部分字节后的异常、压缩器与传输层产生的具体字节另有证明义务。差分执行固定版本的 GET、谱系构建、日志打开和关闭、附件收集、流式文件读取；在压缩器输入处核对归档路径、内容、缺失清单和读取顺序。[路由与日志对照](zip-compare.cjs) · [附件对照](zip-attachments-compare.cjs)

## DSH 网关到会话搜索的组合证明

默认 Web 部署另有会话 Markdown 导出入口。`reads_bound_to_request` 证明 GET handler 发出的会话读取与可选元数据读取都使用 URL 解析得到的同一个 ID。`other_sessions_private` 证明只要这个 ID 的读取结果和渲染器相同，其他 ID 下的任意改变都不影响 HTTP 状态码、正文及被读取的会话。失败分支区分缺失会话和其他错误，输出的固定错误正文独立于原错误的私有消息。成功导出会包含格式化器选取的会话内容，也可能包含该会话的存储路径。定理从通过连接认证且未取消的 GET 开始，服务的读结果和渲染器是参数。差分执行真实 GET 和真实 Markdown 格式化器，对照成功与失败时的完整正文、状态码和读取目标。[路由定理](MarkdownExport.lean) · [源码对照](markdown-compare.cjs)

默认 Web 配置把全文索引的 `openAt` 固定为 `never`。对已通过网关和参数校验、元数据枚举成功且未取消的请求，`stock_outcomes` 给出完整的成功页或错误类别。没有带 cwd 的会话头就返回空页，有则在读取正文前报错。固定这一个元数据条件，任意改变正文本身都不影响结果。该定理观察搜索结果和是否访问全文索引。元数据枚举出错时的错误文本、用时以及其他读取会话的入口各有独立的证明义务。[默认部署定理](WebSearch.lean) · [源码对照](web-search-compare.cjs)

对普通非 owner 的 `session/search`，从网关已验证的命名参数开始，返回值满足三个条件。

1. 端点资源解析成功，至少有一个资源，且主体策略成功加载。每个资源在检查时刻都有一个匹配授权。在首个有效授权之前，同一资源的匹配条件若抛错就停止。没有指定资源时按 global 检权。
2. 控制器按原顺序检查候选行，公开的行恰好是各自检查时刻获准的行。重复 ID、同一 ID 的不同负载、遍历期间策略改变，都保留原来的位置。
3. 输出的 hasMore 等于索引交付的原始标志。两个获准请求返回完全相同的响应，当且仅当可见行序列和这个标志分别相同。

[资源解析与组合定理](ResourceResolution.lean)中的 source_precedence 证明方法 reader 对同一资源种类优先于 lookup/Context，再优先于默认字段或 resolver。高优先级来源失效不会回退。validated_session_search_iff 给出响应的充要条件。[有序授权与逐行过滤](Remote.lean)中的 scan_iff_authorized 用授权项之前的列表前缀定义有序授权，items_exact 按原位置给出独立的声明式结果。owner 和订阅自身快照的特殊规则列在 gateway_iff。

已支持的基本谓词使用 LemmaScript。资源读取、Map 更新、短路分支以及条件回调组合手工翻译为 Lean。具名参数按 JSON 表示，区分 JavaScript undefined、null、数组和异常。descriptor、资源种类注册、已验证的参数和索引给出的候选行是定理输入。对宿主回调使用其在对应调用时产生的值或异常。身份认证、参数 codec、索引和回调的业务正确性仍是独立的证明义务。

[目录用例](compare.cjs)、[网关与控制器](remote-compare.cjs)、[资源解析器](resource-compare.cjs)用固定源码和内存夹具产生预期值。脚本在 Lean 中对同一输入计算生成函数或手译函数，逐次检查是否与预期值相等。组合用例实际调用 prepareInvocation、decide、invokePrepared、SessionController.search 和 allows，观察完整的返回行和分页位。两端共用登记数据、模拟回调及候选结果。

## DSH 审批到工具体

Web 回复入口另有两个定理。`accepted_value_iff` 证明一次已解码的答复值能交给等待者，当且仅当调用 peer 存活、允许应答、身份为 owner、流属于同一 peer、事件 ID 匹配、该流仍持有投递，且回复携带该值。peer 和流按对象身份区分。`one_completion_per_registration` 按任意有限回复序列归纳，同一次注册至多产生一次终局。最后一个流选择 next、明确拒绝和返回值都计入结算。此处从已经登记并投递的事件开始；认证、有效载荷解码、公开 ID 重新登记以后的语义及外部工具副作用是独立边界。[回复定理](Replies.lean) · [网关源码对照](reply-compare.cjs)

[tool_body_iff](Approval.lean) 把 user-approval 的 request/decide、tools 的 serviceAsk、prepare、原生分派和工具体入口接起来。对一次进入原生调度器的调用，工具体能够开始的充要条件是：预策略直接允许，或要求审批并收到有效允许；同时执行上下文创建成功、guard 通过、各个取消检查通过、准备阶段正常结束、wrapper 委托且找到工具。由于这些条件对应不同的源码观察点，可以量化审批等待期间的取消。模型对单次委托观察进入工具体，回调时序以先到的 Promise settlement 表示。

[源码差分](approval-compare.cjs)让真实的审批服务、prepare 和 dispatch 在同一进程中调用，UI 决定与工具体采用内存夹具。覆盖取消、回调抛错、未知回答、服务缺席、缺少 agent 和缺少工具。除进入工具体之外还对照服务最终答复和请求 ID。此命题验证一次调用的放行条件。

### Web 审批针对哪一次执行

DSH 在 createExecution 中把成功读取的工具参数复制并深度冻结，为每次执行生成本地 Symbol。serviceAsk 把同一次执行的 agent、工具名、callId、signal 和可选说明交给审批服务。网关把 agent 身份放在外层帧，移除请求中的 agent 和 signal；正文只保留工具名、callId 和可选说明。approval/asked 日志使用另一个审批 ID，保留工具名、callId 和可选 reason。no_argument_decoder 证明，固定这些身份和说明时，任何函数都无法仅凭这三份直接字段还原任意完整参数。这个结论允许说明依赖参数，也允许界面通过 callId 另查历史。[字段定理](ApprovalBinding.lean)

register_fresh 证明网关成功登记事件时，选用的 ID 不与仍在等待的事件相同。routed_body_iff 把 owner 的正确流、仍待回答的同一事件、allowed-once、服务策略、guard 和取消检查连到工具体接收的调用。once_per_registered_ask 对任意回复序列证明，同一注册至多放行一次。定理针对 Web 回答者直接返回值、一次原生委托且包装器保留工具名和参数快照的路径。它以成功的 JSON 快照为起点，对 JavaScript 堆复制和随机数生成器的实现依赖差分检查。登记过的事件退出以后，其 ID 是否在系统历史中永久唯一是另一项性质。[组合定理](ApprovalBinding.lean)

对照程序用真实的 createExecution、审批服务、网关登记、回复解码、原生分派和无副作用工具体。两个进行中的审批和之后的一次重试共用同一公开 callId；测试捕捉先回答后发请求、重复答复、仍有请求时事件 ID 抽样碰撞，以及等待期间调用方更新原始参数。逐项核对 Host 请求、Web 请求、审批记录和工具体实际收到的参数。外层 Cordis 的转发、策略选择和下游工具由内存夹具提供。[源码对照](binding-compare.cjs)

## 凭据公开视图

DSH 的 [describe_noninterference](Credentials.lean) 连接本地凭据来源优先级、文件密钥预览和 Web 控制器的批量响应。对成功且引用名已验证的请求，按各引用实际读取时刻，若两个存储的公开来源和允许披露的预览信息相同，则响应的字段、条目顺序和值均相同。重复引用按最后一个结果取值。环境或 dotenv 密钥只贡献是否存在及来源，文件预览按 JavaScript 码点数值处理，包含合法 JavaScript 字符串中的孤立代理项。

Pi 的 pi_complete_list_private 连接两种持久存储和 RuntimeCredentials.list，涵盖临时密钥覆盖已有 provider 以及新增 provider 的顺序。[源码差分](credential-compare.cjs)比较完整成功响应，并检查实际返回的字段。错误消息、凭据写入、日志、导出、模型上下文与网络发送使用其他出口。

## DSH 审计记录的写入确认

[JSONL 队列定理](AuditQueue.lean)从已经路由到写句柄的事件开始，分开记录已获后台写入确认的前缀、正在写的批次和仍在缓冲区的后缀。history_run 对任意有限的发布、开始写、确认和失败顺序证明三段连接始终保持原事件次序和重复次数。失败时整批排回在写期间新事件的前面。tool_start_after_drain 证明一次覆盖该记录的 drain 排空后，开始记录已在确认前缀。publish_ack_unchanged 证明仅发布事件时确认前缀保持原值。默认本地部署还装载检查点插件，把这条队列性质用于顶层工具体和模型请求。

[对照程序](writer-compare.cjs)执行固定版本 JsonlSessionHandle 的入队、并发复用、后台 drain、连续序号检查和写入后游标更新。只用内存存储和受控 Promise 模拟底层写入，每一步核对顺序、缓冲区、在写批次以及确认游标。底层文件系统对 persistBatch 返回值的兑现、进程外副作用和物理掉电恢复不在该队列定理中。

固定版本的 base 同时装载 session-persistence-jsonl 和 session-checkpoint-policy。runGroup 先用 settlement.start 记录 tool/call，再准备和分派；tools/execute 在顶层有 agent 时等待 sessions.flush，随后再检查取消。flush 要等待已分派的所有监听器结算。活动写句柄按会话 ID 接收 session/event，并在 session/flush 中依次等待 drainLive 和句柄 flush。没有监听器时 Store.flush 返回 false，插件仍然前进；监听器在场而没有对应写句柄时也会正常返回。[默认配置](../../upstream/packages/bundle/base/cordis.patch.yml) · [工具检查点](../../upstream/packages/session/session-checkpoint-policy/src/index.ts)

top_level_start_before_body 把审批、原生调度、检查点和确认前缀接起来。对已路由的开始事件，进入工具体时即使又发生其他追加或失败重试，开始记录仍在确认前缀。top_level_start_has_synced_batch 进一步定位本次发布后真正成功的批次，即使过去的前缀中已有值相同的记录也成立。对 POSIX JSONL，已有文件要求 writeFile 和文件 sync 都成功；新文件另外需要临时文件发布和会话目录同步。model_request_prefix 证明活动会话首次向下游请求模型数据前，检查点已覆盖先前的日志前缀。[组合定理](Checkpoint.lean)

差分通过实际注册的检查点与存储监听器，执行原生工具入口、SessionStore.flush、JSONL 写句柄和 POSIX 写入方法。内存文件句柄可以挂起或拒绝指定的写入、文件同步、发布或目录同步，逐项检查下游进入次数、已确认批次和缓冲区。该模型以正确路由的记录为起点，编码、映射到物理路径及操作系统同步承诺是外部条件；嵌套调用依赖外层记录，无 agent 的调用没有这一检查点。Windows 的文件发布实现另行处理。[源码对照](checkpoint-compare.cjs)

## DSH 权限预设与本地委托

工具委托需要区分 agent 的创建关系和工具注册表实际使用的作用域关系。`composeFrom` 读取父 agent 保留的预设版本，并把子 agent 的作用域绑定到该版本的键。父子 agent 可以分别位于同一预设之下。`shared_generation_source` 证明一个给定名称解析出的定义恰好来自本作用域的注册，或在无本地注册时来自最近的共享祖先（包括全局表），且每层过滤都允许。定义身份随注册一起比较，同名的两个实现也能区分。[作用域模型与定理](ToolScope.lean)

对于确实形成直接父子链的作用域，`child_execution_bounded` 进一步证明通过直接执行查询的定义要么也能由父作用域执行，要么由子作用域自己注册。这条定理适用于没有传入单步工具集合的 `ToolsService.executable`。创建本地注册的主体是否有权注册、运行中的 `toolSet` 如何由条件选出，以及工具体在 OS 上能做什么，仍需各自验证。源码夹具执行 `composeFrom`、`join`、作用域链读取、过滤、可见视图和直接执行查询，分别比较父、子实际选出的定义。[源码对照](tool-scope-compare.cjs)

`switch_log_provenance` 从同一份请求取出会话 ID 和目标预设。它证明每条已写记录都属于这次查到的会话，网关已按 owner 规则或该会话和动作上的有效授权放行，记录里的值也确实来自所选预设。DSH 按预设名、沙箱模式、审批策略的次序写入有变化的字段。定理允许在任意一次写入后停止。全部写入成功时，`successful_switch_installs_bundle` 证明重放后的两个设置等于目标值。初始状态和恢复分别由 `initial_bundle_from_config` 和 `restore_only_missing` 核查。[预设定理](Presets.lean)

三个字段的变化判断由 LemmaScript 翻译。会话查找、同步投影视图、可选 Auto 注册、预设表查找和已写事件前缀用 Lean 表达。输入从经过 codec 的请求开始，主体、策略回调、两次状态读取、追加结果取各自观察点的值。预设查找以表项、已登记的 Auto 或查无此项为值域。检查器从固定 base 配置读取预设表。差分程序执行源码中的网关、策略判断、会话 resolver、预设服务、两个 setter 和事件折叠器，对照会话 ID、全部变更记录和成功返回的预设名。[源码对照](preset-compare.cjs)

`seed_exact` 描述子会话执行委托播种后的三个有效记录字段。父会话提供的显式沙箱值覆盖已有记录，父会话没有显式值时保留子会话原值。子任务只继承 Auto 或 Full access 的预设身份。有审批服务时写入 `never`。将这一结果传给真实工具调度路径的模型，`child_body_requires_direct_allow` 证明预策略为 ask 的调用无法进入工具体，即使回调给出允许也是如此。此结论适用于正常完成播种、随后未改动审批策略的本地子会话。进程外 provider、独立注册的能力及操作系统实际授予的权限需要另外建模。[委托定理](Delegation.lean)

提取器检查本地启动回调在第一次 await 前捕获父会话，并核对新建分支在 child.session 上使用这份快照。Lean 建模覆盖捕获、追加、重放和调度判定。差分夹具直接执行前三段 TypeScript，比较不同父状态、服务组合和已有种子下的记录次序及最终状态。管理器的异步生命周期用 AST 检查连接位置。[源码对照](delegation-compare.cjs)

### DSH 作用域工具限制的登记与撤销

对 `ToolsService.restrict` 的普通字符串数组输入，LemmaScript 翻译四个验证分支，Lean 证明验证通过的充要条件。需要有调用作用域，至少提供一个 allow 或 deny 数组，每个被点名的工具都在全局或祖先注册表中，且没有保留名 `run_code`。已经被屏蔽的继承工具仍可被另一条规则点名。本层独有注册不在这份可点名集合里。若 allow 和 deny 同时提供，运行时同时检查两者。[验证条件提取](restriction-source.cjs) · [验证与集合成员定理](RestrictionHistory.lean)

在固定注册、父链和查询作用域下，加一条限制只能保留或删去当前的工具定义。若一次撤销让某个继承定义重新可执行，Lean 能从任意有限历史中定位原来通过验证的那次登记。它的过滤器确实拒绝了这个名称，属于本次查询链，撤销令牌对应其登记位置，而且此前没有被撤销过。两份相同内容的规则可以独立撤销。本层自己注册的工具优先于继承过滤。对于已经取得工具集的步骤，恢复可用还要求步骤仍开放、读取者是原 agent、最初候选通过启用判断、当前定义与注册对象身份都匹配。[登记历史与步骤恢复定理](RestrictionHistory.lean)

1,273 项差分断言在同一份注册表上顺序进行 23 次限制申请或撤销，并读取三个作用域和不同时刻取得的步骤。对照运行固定源码的 `restrict`、`resolve`、`executable`、作用域存储和 Cordis effect。定理以普通字符串数组、登记时的作用域和实际到达追加点为输入。宿主怎样向插件发放上下文及撤销句柄，仍需另外验证。[源码对照](restriction-compare.cjs)

### DSH 子 agent 恢复后，谁持有限制的撤销函数

`restoreTarget` 丢弃继承前缀，选择子会话自己的第一条 `subagent/descriptor`。即使这条记录损坏、版本不支持或属于一次性子任务，后续同类记录也不能替代它。对成功恢复且带限制的情况，Lean 从实际记录的 JSON 对象推导出 allow、deny 两个字段是否存在及各自的原始字符串数组，保留顺序、重复项和空数组。掩码由子作用域的 `restrict` 入口验证并安装。所查询工具在该层没有本地注册时，恢复后被这个掩码拒绝的继承工具查不到。[冷恢复和原始字段定理](RestoredRestriction.lean)

子上下文通过 `applyChildOverrides` 调用 `tools.restrict`，丢弃其返回值。Cordis 将包装后的撤销函数登记在调用方 Fiber 上。对于同步完成安装并由 Fiber 直接持有的限制，Lean 证明卸载要先等依赖释放，然后取出该 Fiber 当时的撤销函数。取出时过滤仍然生效。调用已取出的函数时，才能解除相应的限制。在同一作用域里，其他 Fiber 安装的限制、或取出之后新登记的限制，都能保留下来。若工具恢复可见，能从登记历史定位这个 Fiber 安装的、确实拒绝该工具的规则。[所有者与卸载定理](RestrictionOwner.lean)

固定版本的新建本地子任务走 `startLocalNamed`。这个入口传给持久描述符的字段是版本、模式、provider、label 及三个可选模型参数。创建时没有写入历史工具掩码。证明保留了旧日志中已存在掩码的恢复行为，并核对八组可选参数组合实际交给 `materialize` 的快照。

634 项差分断言对照固定版本的描述符解析、恢复管理器、子上下文组合、工具服务、Cordis effect 和 Fiber 卸载。运行中覆盖了等待依赖期间同作用域的变更，以及取出撤销函数后、实际调用前的再次登记和手动撤销。会话服务、祖先查询、其他挂载和启动条件由夹具提供。模型使用已解码的普通 JSON、有效继承条数、稳定的直接持有关系与可区分的登记身份。嵌套 effect 在安装完成后转交清理责任的情况见下节。安装过程中重入和业务层分发回调的授权仍需单独分析。[源码提取](restriction-owner-source.cjs) · [执行对照](restriction-owner-compare.cjs)

### DSH 的嵌套清理能撤销哪些工具限制

当外层 effect 收集一个限制的撤销函数时，它取得了撤销这条限制的能力。Cordis 按函数对象的身份从当前 Fiber 的直接登记表删除它。如果函数属于另一个 Fiber，原登记仍在。如果收集的是 await 包装函数得到的别名，即使同一个 Fiber 的原登记也仍在。两个入口共用一次性状态。正在清理时再次遇到原包装函数会等待已有任务，遇到已调用过的别名则直接返回。[回调身份和调度](NestedCallbacks.lean)

对于一次已完成安装的清理链，Lean 证明在任意有限段成功、暂停和失败的执行中，每个实际撤销的限制都能从起点沿已收集的回调追溯，并且在本次执行中只撤销一次。如果工具注册和作用域链固定，清理使工具重新可见，必然有一个可追溯的撤销函数解除了此前确实拒绝这个工具的规则。从某个 Fiber 直接持有的起点撤销另一 Fiber 的限制，必然经过至少一次跨 Fiber 收集。所有包装函数均未被调用且每个清理都成功时，最终撤销的恰好是所有可达的限制，重复引用不影响结果。[来源和保留定理](NestedCleanup.lean) · [正常完成的充要条件](NestedCompletion.lean) · [工具恢复可见和跨 Fiber 定理](NestedCallbacks.lean)

156 项差分断言对照固定版本的 Cordis 清理、DSH 工具限制及公共工具查询。观测包括同一作用域中两个 Fiber 的直接登记表、实际撤销顺序、工具可见性、同步抛错、异步等待或拒绝，以及正在清理的函数被第二条链遇到时的行为。源码分类分支经 LemmaScript 生成 Lean，回调身份、队列和等待状态由手写 Lean 表述。定理描述一次清理链的执行，允许进入时已有包装函数被调用。多条链同时撤销时的结论见下节。[源码投影](nested-cleanup-source.cjs) · [源码差分](nested-cleanup-compare.cjs)

### 多条清理链同时撤销工具限制

DSH 中的多个 Fiber 可以共用同一工具作用域，也可以收集同一个撤销函数。默认子任务的安装入口直接丢弃返回值。这里的双链轨迹由夹具显式交接句柄，用于验证宿主的权限机制。每条清理链有自己的队列，所有链共用每个包装函数的一次性状态。在安装已经完成的条件下，Lean 证明任意有限交错中，每次撤销都能归到一条实际执行链，并沿该链的收集关系追到相应限制。同一包装函数在所有链合起来最多撤销一次。如果该包装函数及其别名从未被其他 effect 收集，能撤销它的那条链必须以它本身作为起点。若工具注册和作用域不变，清理使继承的工具重新可见时，必然有一条这样的链撤销了原先拒绝该工具的规则。对已经取得许可集合的步骤，工具恢复可执行还要求步骤保持开放、读取者作用域正确、定义和登记对象与最初获准时一致。被解除的规则可以追溯到登记日志中一次通过校验的安装。[执行归属](SharedCleanup.lean) · [工具可见性](SharedVisibility.lean)

Cordis 在清理回调返回 Promise 之后才公布进行中的任务。另一条链若在回调内部同步重入，可能已经看到包装函数被调用，却还等不到该 Promise。公布之后遇到已调用的原始包装函数，会加入同一任务，并接收其成功或失败。通过 await 取得的别名没有对应的进行中任务记录。对于所有相关队列都已排空、每一步均未失败的调度，最终撤销的集合恰好等于各参与起点能到达的限制的并集，无论哪条链先执行。从相同的工具状态和起点出发，两种满足这些条件的调度最终保留相同的规则，顺序也相同。[等待条件](SharedCleanup.lean) · [空队列定理](SharedCompletion.lean) · [Cordis 固定源码](../../upstream/vendor/cordis/src/fiber.ts)

704 项新增差分断言覆盖 24 种双链调度以及运行中任务的四种返回值组合。每种调度比较中途和结束时的公开工具查询、清理状态，以及实际撤销发生在哪条链上。同时检查许可集合在限制安装前或安装后取得、已经关闭或被其他作用域读取时的真实执行入口。用 Node 异步上下文记录回调来源。模型把 Promise 的公布和结算作为外部事件。等待可以持续，不假定调度公平。下节给出默认子任务同步安装与通知期间的回滚。业务层如何授权调用者取得撤销函数仍需单独审查。[源码提取](nested-cleanup-source.cjs) · [交错差分](shared-cleanup-compare.cjs)

### 工具限制安装失败时，冷恢复会发布子任务吗

默认子任务通过 `applyChildOverrides` 给子作用域安装限制。Cordis 先在所属 Fiber 登记包装函数，作用域层追加规则并交出撤销函数，然后才同步发出 `tools/change`。因此监听器被调用时，沿继承链查询已能看到新的拒绝规则。若监听器当场抛错，Fiber 立即回滚。撤销通知再次抛错时，调用者收到第二次错误，先前的规则已经移除。若监听器返回一个随后拒绝的 Promise，事件服务继续同步调用剩余监听器。若另一个步骤在安装通知中取得工具许可，最初被隐藏的工具不会进入这个步骤的许可集合，即使回滚后它又对新步骤可见。[安装与事件语义](SetupRollback.lean) · [子任务入口定理](ChildRollback.lean)

回滚针对这次追加的唯一身份。对于任意有限的同步监听器增删限制记录，回滚后剩余规则及其顺序，与只执行那些增删的结果完全相同。包括监听器追加相同过滤条件、撤销旧规则和修改其他作用域。若无待释放依赖的所属 Fiber 在通知期间开始卸载，会立即取走包装函数，等到后续 Promise 任务才调用它。安装已失败时这个调用不会重复撤销；安装成功时，限制可以在同步返回之后才被解除。定理以作用域中的工具登记稳定、宿主成功执行内存操作为前提。监听器修改其他服务的副作用不在规则回滚范围内。

对可恢复描述符，`failed_restore_never_publishes` 把这次回滚接到实际代理工厂的初始化顺序。在其他启动条件都满足时，同步通知错误会走保留收件箱的取消分支。此时会话已经发出公告，子 agent 未进入代理注册表，管理器也未登记驻留实例或发出 `subagent/start`。恢复是否需要安装限制仍由子会话自己的第一条描述符决定。[冷恢复组合定理](ColdRollback.lean)

84 条源码执行轨迹产生 1,346 项 Lean 对照。其中 24 条经过实际的 `restoreTarget`、`materializeTracked` 和代理工厂的维护回调，同时覆盖有无命名预设。监听器的抛错与重入由夹具注入。夹具还提供持久存储、祖先查询、其他启动服务及注册表观察点。工具服务、作用域存储、事件派发、Fiber 安装和卸载使用固定版本源码。检查覆盖安装和回滚的公开工具查询、规则身份、通知前缀、错误来源，以及子 agent 的发布顺序。源码中可直接翻译的判空条件由 LemmaScript 生成，生成器从 AST 读取追加、交出撤销函数、通知与删除的次序。[源码投影](setup-rollback-source.cjs) · [执行对照](setup-rollback-compare.cjs) · [工厂对照](cold-rollback-fixture.cjs)

### 每一步的工具许可

DSH 的 Agent.preStep 调用 ToolsService.resolve，按最初可见的工具表逐项等待激活条件。在拒绝或准备失败时，preStep 释放已经生成的集合。普通步骤在退出时调用 dispose。工具批次收到同一集合，原生执行在查找工具时再次调用该集合的 view。usable_iff 给出一次读取能见到该条目的四个条件：集合仍开放，请求来自原 agent，条目在开始时已获准，当前可见的工具定义和注册仍分别是当时的同一个对象。没有标记为条件工具的条目不调用条件函数；取消或条件抛错时，解析不会发布部分结果。[步骤许可定理](StepAdmission.lean)

shared_child_source 连接了这条性质和子 agent 的作用域。在复用预设版本的部署里，每个获得步骤许可且仍可用的工具，要么来自子作用域自己，要么来自通过全部限制的共享祖先。独立注册工具的授权来源需要另外证明。差分实际运行 Agent.preStep、ToolsService.resolve、作用域 view 和原生 resolveExecution，比较工具名的顺序和定义对象身份。覆盖等待期间替换注册、复用相同定义的重新注册、移除、取消、跨 agent 读取和重复释放。模型将异步条件的返回或异常以及相应时刻的取消作为输入。[源码对照](step-compare.cjs)

## DSH Web 请求中的凭据和日志

[凭据选择定理](Authorization.lean)覆盖候选连接构造、按账单顺序读取凭据、首次选定后停止、绝对地址与相对路径两种绑定方式。对于绝对地址，即使最后读取失败，只要实际向存储索取了凭据，对应种类就已获调用方接受，接收地址与候选部署同源且没有 URL 用户信息。API 密钥由存储返回并经有效性检查，签发的头名取自请求。账户 token 另受登录状态、模拟 token 前缀与发行方策略约束。URL 解析器及原始凭据存储属于外部接口，API 密钥存储接口返回的是已经过源码 trim 的字符串。

[发送定理](WebEgress.lean)把成功授权接到实际 fetch 边界。Messages 搜索用同一份设置快照组装授权地址和发送地址。Search/Fetch API 采用凭据服务返回的目标，在部署的 origin 后拼接固定操作路径。两种请求都用 POST 并设置 redirect 为 error。默认 fetch provider 是 http，DeepSeek Fetch API 的结论以选用该 provider 为前提。Messages 搜索还证明当公开输入和执行分支相同时，任意两份成功签发的凭据产生相同的请求日志和 HTTP 正文。日志是否出现可受授权失败或取消影响。证明范围止于发给 fetch 的请求。

[AST 投影](extract-web-payload.cjs)从源码对象、数组、展开和模板表达式生成 Messages 的完整请求正文、日志及两条路径的头部合并函数。[离线对照](egress-compare.cjs)运行固定版本的凭据服务、账户解析、Web 搜索及工具发送函数。存储、注册表和网络使用内存替身，对照实际读取顺序、授权结果、整条请求日志以及送给 fetch 的地址、方法、重定向选项、头和 JSON 正文。

## Pi 内置 ChatGPT OAuth 的初始请求

[Lean 定理](PiOAuth.lean)描述授权码交换与凭据刷新送到 fetch 的第一条请求。URL、POST 方法、公开请求头和有序表单字段从[固定源码的 AST](extract-pi-oauth.cjs)投影到 LemmaScript。授权码交换把授权码和 PKCE verifier 送入表单。刷新要求已保存的客户端 ID 是含有非空白字符的字符串，然后把原样的 ID 和刷新 token 放入表单。给定这两个值，替换旧 access token、scopes 或过期时间不改变请求。模型对齐 JS trim 所用的空白字符集合，在 fetch 编码表单前观察键值和顺序。源码省略 redirect，后续接收方由运行时决定。证明从调用这两个内部函数开始，OAuth 提供方须已被选用。[离线对照](pi-oauth-compare.cjs)执行实际 TypeScript 并在首次 fetch 入口截取请求与取消信号，同时核对客户端 ID 无效时的提前拒绝。

### 授权码和刷新表单实际发往哪些 HTTP 请求（D1、D2）

`issued_form_trace` 以原版 Pi 生成的授权码交换或刷新请求为起点。对任意长度的响应序列，定理给出实际携带表单的所有分派目的地、顺序和每次发送的完整编码正文。它沿用默认 CLI 安装的 Undici 及其重定向次数限制。Fetch 将 POST 改为 GET 并清空正文后，后面的所有分派都没有该表单。接收策略可同时约束 origin、路径和查询串。`authorized_recipients_iff` 证明，检查计算出的目的地列表是该策略在这次分派上成立的充要条件。[Lean 定理](PiOAuthTransport.lean)

`credential_substitution` 固定 Fetch 的响应状态和已接纳、解析后的目标。如果带表单的目的地都获准，替换授权码、PKCE verifier 或刷新 token 后，公开的目的地、方法和认证头相同，所有未获准目的地看到的正文也相同。授权端可以接收表单。出站观察止于 HTTP 分派；DNS、代理、TLS、时间、报文长度，以及凭据是否改变服务端响应是独立边界。[重定向控制流](PiRedirect.lean)

编码使用进入 URLSearchParams 后的 Unicode 标量值。本次核对使用 Node v26.4.0。提取器读取运行时内置的 URL 序列化实现，将 ASCII 表与空格规则交给 LemmaScript；UTF-8 字节、百分号编码及字段拼接由 Lean 表达。核对的 Node 实现发生变化会触发源码复核。[编码投影](extract-pi-form.cjs)

离线检查运行原版 Pi 的两条凭据流程以及锁定的 Undici，通过禁用网络的 MockAgent 观察 HTTP 分派。328 项对照包括全部 ASCII、UTF-8 长度边界、孤立代理码元、两种表单的完整正文、不同重定向序列及未获准端可见的请求字段。所有端点响应都由测试提供。[源码对照](pi-oauth-transport-compare.cjs)

### Pi 收到令牌后会写什么，登录界面会显示什么（D2、O3）

`document_exact` 从 ChatGPT 令牌端点的响应推导交给默认凭据文件写入器的文档。授权码交换要求 ID token、access token、refresh token、scope 均为非空白字符串，有效期秒数有限且为正，scope 包含直接使用令牌的权限。刷新沿用这些字段校验，跳过 ID token 检查。验证与写入之间还要经过调用方取消竞争、存储锁和写前检查。对已解析的普通凭据 JSON 对象，更新只替换所选 provider 的属性，其余属性保留。记录包含 access、refresh、clientId、scopes、expires 和类型；替换同样有效的 ID token 连私有写入内容也不改变。到期时间按 JavaScript 双精度计算，结果溢出时 JSON 中为 null。[定理](PiGrant.lean)

`login_file` 刻画凭据写调用正常返回的条件。`login_finished` 还要求后续锁检查、缓存更新和本地模型状态同步均完成，界面才进入登录完成回调。文件写入请求采用 0600 模式；实际文件权限、失败写入的部分内容及掉电持久性取决于文件系统。这两条定理覆盖默认登录的凭据写入，起点是令牌端点结果和调用方的取消竞争。刷新定理截至凭据解析。更新前的文件内容、锁与系统调用结果、时钟、同步结果和抛出值的文本是观察输入。

`chat_substitution` 固定公开字段、读取结果和调度。保持验证结果不变时，替换响应中的 token 值，登录界面交给主题组件的错误文字相同。HTTP 失败另有精确结论。若调用方仍在等待且 HTTP 状态相同，两个错误行相同，当且仅当实际用作说明的文字相同。Pi 对非空响应正文直接采用原文，读取失败或正文为空时采用 HTTP 状态文字。服务端返回内容需要计入披露边界。同步异常对象本身还持有凭据，登录界面只选取它的消息。证明止于组件收到的文本与进入完成回调，终端绘制和其他调用方如何记录异常各自有独立的观察范围。

269 项离线差分观察执行了原版 provider、令牌解析、Models 登录、RuntimeCredentials、AuthStorage、文件后端的异步锁流程及交互界面。固定的外部响应、锁与文件系统、时钟和模型目录替身覆盖字段校验、文件更新、锁丢失、取消、写后故障和同步失败。[源码对照](pi-grant-compare.cjs) · [LemmaScript 投影](extract-pi-grant.cjs)

### 两个 Pi 请求同时刷新凭据时，各自使用哪一版（D1）

默认 ChatGPT 普通鉴权先检查已读凭据是否进入五分钟窗口。需要刷新时，程序拿到凭据文件锁后，按所选 provider 重新读文件并再判断一次。通用目录辅助方法 resolveRefreshCredential 使用到期时间本身；对照也直接调用了该方法。原装 openaiProvider 定义未声明 refreshModels，这项辅助方法对照单独计算，默认 OpenAI 使用路径的结论依据普通鉴权入口。对于锁内已经删除或换成 API key 的记录，OAuth 刷新停止。若仍需刷新，令牌请求表单的 client ID 和 refresh token 都取自锁内这次读取。`history_wire_authority` 对任意长度的锁内执行历史给出发起请求的位置、对应文件状态及每一跳带表单的目的地和正文。`delivered_source` 给出交给调用方的 access token 来源，分别覆盖初读后直接返回、锁内复用以及刷新并写入后返回。[Lean 定理](PiRotation.lean)

`one_rotation` 证明，在同一规范文件的串行持锁区间内，第一次刷新成功写入，且新凭据在每个后来者锁内检查时仍满足它的有效期要求，则整段历史只发出一次刷新请求。后来者可以有旧的初读结果。普通鉴权的五分钟窗口用于触发刷新；调用方显式要求最短有效期时，还会在刷新后重新检查。写文件失败后，继续执行所见的内容取自重新读取的观察。能解析的 OAuth 记录按字符串凭据和 JavaScript 数值比较建模，过期时间序列化为 null 后，重新比较时按零处理。

排队期间的取消会阻止进入刷新回调。回调开始并通过取消检查后，Pi 移除等待信号的监听器，使用独立的 15 秒超时。等待鉴权结果的调用方可以先返回，已开始的刷新仍可完成并保存；文件和外部服务的失败仍然有效。持锁排他结论依赖目录创建的原子性、稳定的规范路径和有效持锁期。对于已存在且修改时间仍新鲜的锁目录，定理证明本次加锁尝试不会开始令牌请求。过期锁接管、其他进程绕开文件锁改写文件、代理与实际 TLS 对端各有独立边界。此处只追溯返回给调用方的 access token；使用该 token 的后续模型请求另行验证。[源码投影](extract-pi-rotation.cjs)

482 项差分观察包含真实临时 auth.json、两个独立凭据存储、实际锁竞争和指向同一文件的符号链接。检查先观察到第二个调用收到 ELOCKED，再让第一个调用完成，核对两次调用各自产生的请求、文件写入与返回值。锁状态分支另用可控的文件观察核对边界时刻、重新尝试和探测失败。OAuth 服务用内存响应替代。[源码对照](pi-rotation-compare.cjs)

### Pi 的 ChatGPT 登录凭据怎样进入模型请求（D1、D2）

在所选模型沿用内置 OpenAI Responses 地址、没有额外凭据或认证头覆盖、请求钩子保持默认行为时，首次请求以 POST 发往 `https://api.openai.com/v1/responses`。对模型刻画的任意次重试及 Fetch 接纳的重定向，仍带认证头的每一跳都指向同一 HTTPS origin。该头来自此次鉴权实际交付的 access token，覆盖直接读取、锁内复用和成功刷新写回三条路径。此处的接收方指 HTTP 请求的目标，代理选取、DNS 与 TLS 对端身份仍依赖运行环境。[接收方定理](PiResponses.lean)

构造正文时，Pi 读取 token 是否以 `sk-` 开头。在默认地址，两类 token 对应的 `temperature` 等字段处理可以不同，最终采样参数也会参与合并。在两份有效 token 属于同一类、公开模型与选项、转录、公开辅助函数结果、失败和重定向观察一致时，替换 token 保持每次请求和每跳的目标、方法与正文。源码投影将正文构造器的两处分类判断提为布尔输入，检查其余选项读取的字段名。该请求路径中的 JSON 字段构造由下文的 Lean 翻译覆盖。[投影](extract-pi-responses.cjs) · [正文定理](PiResponses.lean)

155 项差分观察经过凭据存储、请求准备、Responses 适配器、SDK 和离线 HTTP 分派，覆盖直接读取与刷新、两类 token、重试耗尽、重定向和采样覆盖。跨类别检查还核对了真实请求正文中 `temperature` 的变化。对照使用固定源码的提示词转换、推理等级选择与提示缓存辅助函数，网络使用内存响应。[对照程序](pi-responses-compare.cjs)

### Pi 推理请求的 JSON 正文能透露哪些凭据信息（D2）

固定模型、转录、兼容选项和公开辅助函数行为，在默认 OpenAI 地址更换有效 token 后，任意一个正文观察结果发生变化，必须同时满足两个条件。第一，token 的 `sk-` 前缀分类不同。第二，当前公开输入下两个分类生成的记录在这项观察上确有不同。这两个条件也足以区分两次观察。观察可以取整个 JSON，也可以只取一个字段。采样参数最后写入，因此一次跨类替换是否真的能从某字段观察到，取决于这些覆盖值。对于同类替换，定理进一步覆盖每次适配器重试以及相同重定向序列的公开观察。[字段与发送定理](PiBody.lean)

分类条件由 LemmaScript 翻译。对象解构、条件赋值、动态取字段、空值合并和对象展开由一个针对固定语法子集的 AST 翻译器处理。它逐句翻译 `buildParams`、`getConfigurationUpdateEffort`、`resolveSamplingParams` 和三个缓存辅助函数，生成 `PiBodyCode.lean`；遇到未知语句或表达式时提取失败。Lean 用普通对象的有序字段模拟写入，保留显式 `undefined` 的覆盖效果，到 JSON 输出阶段才省略。模型面向符合这些接口类型的普通数据、Unicode 标量字符串和有限数值；依赖对象原型、访问器或自定义序列化的行为在此范围之外。缓存键截取、环境取值和推理等级选择已在 Lean 中计算。顶层工具表由 Lean 从转录独立计算。严格 JSON schema 的转换已接到工具声明。消息正文渲染仍是函数边界。记录到 UTF-8 正文的转换见下文的字节定理。[翻译器](extract-pi-body.cjs) · [对象语义](PiBodyValue.lean)

源码对照共检查 118 次正文构造，每次分别核对分类与完整 JSON，一共 236 项。55 次取 SDK 交给离线 HTTP 分派器的实际正文，另 63 次直接运行源码构造器。后者覆盖缺省选项、等级映射、工具声明、不同缓存策略、数值边界以及显式 `undefined` 覆盖。工具的选择、顺序和顶层声明字段均由 Lean 计算。消息渲染的结果单独与调用参数绑定。环境、缓存键和推理等级的返回值由 Lean 独立计算。JSON 比较按解析后的字段和值进行；已有的 155 项请求链对照另行核对所观察的原始正文字串等信息。[对照程序](pi-body-compare.cjs)

### Pi 下一次请求的顶层工具声明取自哪里（P1、D2）

固定 Pi 的 OpenAI Responses 适配器。工具声明有两个位置：请求的顶层 `tools` 字段和消息 `input` 中的工具变更。运行时先把调用方给的初始工具放进第一条系统消息。无法在中途表达变更时，顶层取当前工具表。支持在消息中完整声明时，顶层为空。在允许保留中途系统消息、但只能在消息中新增工具时，顶层取一段系统消息前缀的结果，之后的新增留在消息中。前缀至少包含开头的系统消息（如有），一直延伸到最后一次删除或同名重复声明。已删除的名字再次出现也计作重复。

对上述前缀中的任意有限历史，单个名字的当前定义等于它最后一次相关更新的结果。每条系统消息先删除再添加；替换现存名字保留其位置，删除后再添加会排到队尾。系统消息序列和首条是否为系统消息相同时，其余角色携带的内容无法改变所选前缀。对于成功转换的顶层声明，Lean 证明每项保留对应定义的名字和列表顺序。消息中向模型展示了什么、最后的采样参数是否覆盖 `tools`，以及本地执行器是否放行，是三个不同的观察位置。[历史与声明定理](PiTranscript.lean) · [执行入口定理](PiInvocation.lean)

LemmaScript 翻译适配器的能力判断；Lean 手写有序 Map、重复声明检测、声明字段构造和转换失败的分支。专门的 209 项差分包括 9 次初始上下文归一化、10 段历史在 8 组能力配置下分别对比原始定义列表和实际顶层声明、30 组逐工具成功或失败的转换和 10 组 grammar 校验。grammar 检查覆盖 Lark 优先级、Unicode 空白和必需输入字段，发送时保留原始定义。另有 3 条离线 HTTP 重定向链从调用方的初始工具出发，经过删除与重加，再核对最终字节。消息 `input` 的渲染仍使用固定源码的结果。[源码能力判断](extract-pi-transcript.cjs) · [转录对照](pi-transcript-compare.cjs)

### Pi 会给严格工具声明发送哪些参数约束（P1）

对固定 Responses 适配器使用的普通、无共享引用的 JSON 树，Lean 已实现 `makeStrictJsonSchema`。源码的禁用关键字、缺少类型的判断、额外属性的拒绝条件和可选属性的处理条件由 AST 提取并交给 LemmaScript。Lean 对属性、联合分支和数组元素递归转换，保留注释字段。对成功的根对象，已证明输出的 `required` 恰好是原属性名按 JavaScript 枚举顺序排列的列表，`additionalProperties` 为 false。原来可选且不允许 null 的属性会被包装成与 null 的联合。支持严格模式且转换成功时，工具声明采用这棵转换后的参数树；要求严格而转换失败时，这个工具无法生成声明。该性质约束发送给模型的参数描述，本地执行时的参数校验见工具调用入口。[转换定理](PiStrictSchema.lean) · [声明定理](PiTranscript.lean)

174 项专门对照包含 73 棵成功树和 101 项拒绝。成功时逐字比较完整 JSON，覆盖嵌套的对象、数组、联合、数字属性名以及 16 层组合。另有一次真实 SDK 经离线重定向发送严格工具声明的字节检查。JavaScript 对象之间可以共享同一可变子节点；`structuredClone` 保留这种引用关系。对照另行确认，同一嵌套子节点被访问两次时，第二次可能遇到第一次改写出的对象联合而拒绝，展开成独立树则成功。引用共享、循环对象以及其他 provider 自定义的关键字检查仍在本证明范围之外。[严格转换对照](pi-schema-compare.cjs)

### Pi Responses 实际发送的正文有哪些字节（D2）

固定公开输入、最终缓存策略、错误和重定向序列，替换同类有效 token 后，各次重试和各跳的目标、方法、正文有无及 UTF-8 字节相同。请求记录从字段列表构造，因此根节点总是对象。SDK 观察根对象的 `stream` 布尔值来选择响应解析器，观察回调返回 `undefined`，保留送入 JSON 编码器的值。对于本文支持的普通对象，嵌套 `stream` 不影响这个决定。编码定理直接使用 Lean 的具体编码函数。[字节定理](PiJSONWire.lean) · [SDK 与 Fetch 源码投影](extract-pi-wire.cjs)

编码覆盖有序普通对象、数组、有限数字和 Unicode 标量字符串。索引属性按数值排序，其余键保持创建顺序。对象中的 `undefined` 被省略，数组中对应位置编码为 `null`。数字模型用整数运算求 binary64 舍入格点；对选中的十进制候选，已证它回舍到目标位模式，且排在它之前的候选都不匹配。全部有限位模式的最短十进制候选存在性，以及整个编码器与 V8 的语义等价，仍缺机器证明。孤立 UTF-16 代理项、循环对象和自定义 `toJSON` 不在当前数据模型中。[数字模型](PiJSONNumber.lean) · [ECMAScript 数字格式](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-number-tostring) · [JSON 序列化](https://tc39.es/ecma262/multipage/structured-data.html#sec-json.stringify)

差分检查比较 118 个源码请求正文的完整文本，并在 55 条实际适配器发送链中比较每一跳的字节与目的地。离线分派器先消费固定版本 Undici 交给传输层的字节迭代器，再由 MockAgent 返回内存响应。另外 151 组检查覆盖 2,202 个由 IEEE 位模式独立还原的浮点数、16 个 SDK 请求的文本、UTF-8 及解析器选择，以及属性索引边界。[请求链对照](pi-responses-compare.cjs) · [编码对照](pi-wire-compare.cjs)

### Pi 的环境变量何时能影响推理请求正文（D2）

环境经由缓存保留策略进入这条请求路径。有显式策略时直接采用该值。未指定时，程序读取 `PI_CACHE_RETENTION`，值为 `long` 时选择长缓存，其余情况选择短缓存。Node 先取请求内该名称对应的非空值，再取进程内该名称的非空值。固定这两个读数与显式策略，其他环境变量可以任意变化。对任意两个运行环境，只要最终缓存策略相等、其余公开输入和 token 分类相同，构造出的记录就相等。该结论涵盖同一失败与重定向序列中的全部重试。[正文与重试定理](PiBody.lean)

Bun 有一个额外条件。进程存在且环境为空、前面的取值均未命中时，才会查询环境缓存；首次查询尝试读取 `/proc/self/environ`。重复键采用最后一项，读取失败也会初始化空缓存。以后即使文件内容变化，已初始化的缓存仍被复用。因此，仅增加一个无关进程变量就可能使 Bun 跳过文件读取，从而改变最终缓存策略。定理中的文件输入是一次 UTF-8 读取的字符串或失败结果。缓存键按字符取前 64 个 Unicode 标量。推理等级的选择按源码先向较高等级查找，再向较低等级回退。[环境与选择模型](PiBodyHelpers.lean) · [源码提取](extract-pi-options.cjs)

辅助函数差分包含 109 组 Lean 检查。覆盖 7 个缓存键边界、20 条各含 6 次连续读取的环境历史，以及七个推理等级的全部 2187 种缺失、显式禁用和显式映射组合。另查关闭推理的模型。每种组合核对可用等级和 8 个请求等级的选择。Bun 分支实际执行固定版本的读取函数，进程和文件由内存替身提供。[辅助函数对照](pi-options-compare.cjs)

## DSH 工具结果的日志归属

工具批次把开始时 session.append 返回的工具调用序号保存在对应槽位，提交结果时写入该槽位的序号。Session 的单条和插件追加在取完数据快照后使用当前日志长度，批量追加为每一项加上批内下标。恢复构造器检查输入序号与下标相等。[序号定理](JournalSeq.lean)证明，对任意通过该检查的种子和任意有限次上述追加，已提交序号始终从零连续。即使复用公开调用 ID，两次开始的引用仍不同。恢复保留原前缀的情况下，后续追加不会改变种子中的位置。序号的命名空间是一份会话日志，分叉复制的前缀可在不同会话出现相同序号。

[提取器](extract-journal.cjs)检查固定源码中分配序号、写入日志以及取回开始序号的位置，算术和种子检查经 LemmaScript 翻译。模型观察实际进入日志的记录，依赖 JavaScript 数组有效长度范围及同步提交阶段的顺序。[离线对照](journal-compare.cjs)执行 Session 的构造、单条、批量、插件追加和工具批次的开始及结算，检查恢复种子、重入被拒、同名调用倒序结算时的实际序号。表面状态校验及观察者使用内存替身。

## DSH 冷恢复的发布与会话对象身份

[发布定理](SessionRegistry.lean)将会话公开 ID、JavaScript 会话对象身份、注册表项身份分别建模。登记成功只更新给定 ID 的 Map 项和给定对象的 WeakMap 项。开始公告前，WeakMap 找到的登记实例必须等于 Map 的当前实例，而且状态必须是 pending。源码随后将状态改为 dispatching，再把原会话对象传入同步 session/created 监听器。旧登记对后来复用同一 ID 的实例执行清理时，注册表保持原状。对象身份由互异的标识表示，作用范围是一个 SessionStore。

普通冷恢复把准备好的会话对象交给 initializeAgent。在 runMaintenance 内等待未存后缀写入后，再登记和发布同一对象。结合冷恢复定理，收到创建通知的历史等于被选日志、修复记录、恢复标记以及准备后该会话已追加的事件。后者是定理的输入。在检查该事件历史时假设会话只追加、已有事件内容固定。结论针对监听器实际收到参数的时刻，之后的 setup、其他监听器和 agent 公告仍可能失败。[源码绑定](extract-registry.cjs) · [身份对照](registry-compare.cjs) · [发布回调](registry-fixture.cjs)

冷恢复夹具执行固定源码的维护回调、后缀写入与 SessionStore 的登记和创建通知。它核对通知中的对象引用与完整事件列表，并覆盖初始化前出现新增记录的情况。驱动生命周期、投影、其他订阅者及持久设备使用替身。注册表另行对照同 ID 的不同对象、重复通知和清理旧实例后的实际交付。

## DSH 单次调用的沙箱扩权

[权限来源定理](Escalation.lean)以启用沙箱的工具和通过普通参数校验的调用为起点。对 Bash、PowerShell、文件变更以及选用的 PTC 程序执行器，在构造的策略里，模式等于部署默认值、来自该会话的一条 sandbox/mode 记录，或来自本次批准的严格扩权。审批携带原 agent、工具名、callId、目标模式和理由。标准审批服务必须能完成审计写入，策略允许询问，取消没有抢先，回答为 allowed-once。只改模式，保留工作区、额外可写目录和会话 ID。replay_only_policy_rows 和 transcript_cannot_widen 对任意长度的日志证明，替换普通消息及工具结果不改变此处的权限结果。历史上是谁写入 sandbox/mode 和 approval/policy，需要在写入口证明。

plugin_manager 门口请求固定的完全访问模式，再检查取消。manager_entry_iff 给出了进入管理器的充要条件。当前会话已经处在完全访问模式时沿用现有权限。在较窄模式下，需要本次审批。标准 Web 预设还要求 profileContext 存在。Bash 与 PowerShell 的默认挂载取决于操作系统。PTC 程序执行器的结论以选择相应预设为前提。

[提取器](extract-escalation.cjs)将严格扩权表、审批结果、日志标签判断与管理操作的理由模板送入 LemmaScript。适配层单独处理提前返回、异步审批、取消以及策略对象复制。Bash 和文件工具允许重复请求当前模式时省略理由，PowerShell 与 PTC 的成对参数校验更严格。模型以 JS trim 的空白判定、审计写入的成功或失败以及外部工作目录服务为输入。[离线差分](escalation-compare.cjs)执行固定版本的会话投影、策略解析、审批服务及各工具的请求构造，在发生任何 shell、文件写入、程序运行或插件管理操作前截取结果。它对照完整策略字段、实际审批调用和拒绝路径。内核对策略的实际执行、进程启动后权限变化以及认证主体的来源仍是独立边界。

## DSH Web 的 /permission 命令

Web 客户端把会话 ID、命令行和附件传给 commands/execute。agentId 同时用于网关的 session 资源检查和后台的 agent 查找。登记 agent 时，其公开 ID 必须等于其会话 ID。原装 permission 命令从收到的 agent 上取出会话，并拒绝附件。对同一条远程请求，授权策略可以检查整行命令。[Web 命令定理](WebPermissionCommand.lean)

command_write_authority 证明每条成功追加的权限记录都对应本次命令的开始记录。调用者是 owner，或在网关检查时获准对目标会话执行 commands/execute。写入的预设、沙箱模式或审批策略来自命令点名并已公布的预设，Auto 还须通过自己的准入。命令可能只写入部分记录。completed_switch_installs_bundle 证明两次审批策略读数一致、且计划已全部写入时，重放结果恰为选定的沙箱和审批配置。command_session_binding 将变更关联到实际注册表选中的会话对象。

command/run 数据包含命令 ID、名称、原始参数和固定的 user 来源标签。admitted_roles_same_journal 证明，同一个动作分别由 owner 和获授权成员执行，在命令 ID、输入、会话和写入结果固定时，两者产生相同的完整开始记录数据和权限变更序列。该标签不足以单独恢复发起人的角色。结论限于有效的原装命令定义、已解码的网关请求与已提交的日志前缀。其他订阅者可另行记录身份。

[提取器](extract-permission-command.cjs)将命令处理器的提前返回、名称检查和审批 setter 的重复值判断交给 LemmaScript，并从源码对象表达式生成完整开始记录数据。Lean 适配命令前缀解析、JS 空白、注册表、资源检查与顺序写入。[离线对照](permission-command-compare.cjs)执行实际网关、参数解析、注册表、命令和审批写入，在两个内存会话之间核对接收对象、开始记录、已写序列与最终状态。覆盖中断、取消、重复预设、未授权请求、条件授权和写入后的通知失败。

## Pi 重放中真实结果与补写结果的归属

内置 provider 调用 transformMessages 准备模型输入。第一遍会重写跨模型调用的 ID，并保存旧 ID 到新 ID 的映射，供后续工具结果使用。第二遍按 assistant 消息分批统计结果。synthetic_results_exact 对任意长度的历史给出了完整判定：只考虑未出错、未中止的 assistant 消息，逐个保留其调用顺序，检查到下一条 user 或 assistant 消息为止（或历史末尾）的所有结果。缺少同一规范化 ID 就恰好为该调用补一条。system 消息不会结束这个区间。actual_results_preserved 证明每个真实工具结果仍按顺序保留原消息位置、规范化 ID 和工具名。one_result_covers_reused_id 证明同批复用 ID 时，一条结果足以让两次调用都没有补写记录，即使工具名不同。[重放定理](PiReplay.lean)

[提取器](extract-pi-replay.cjs)将同模型判断、中止判定和结果 ID 重写条件交给 LemmaScript，同时生成补写记录的完整 JSON 构造器。[控制流翻译](extract-pi-replay-control.cjs)从第二遍扫描和收尾函数的 AST 生成分支、状态操作和输出顺序，按源码位置处理 continue。extracted_scan_eq 在 Lean 中对任意起始状态和输入历史证明，此控制程序产生的整个工具归属观察序列等于用于证明显式查找区间的状态机。wire_records_exact 还给出了每条补写结果的完整 JSON，时间戳取该次时钟读数。第一遍的映射表和回调仍用人工适配；同一规范化函数的每次返回作为输入，消息转换或回调抛异常不产生返回列表。

[离线对照](pi-replay-compare.cjs)直接执行固定 Pi 源码的完整 transformMessages。对原始行观察来源位置和工具归属字段，对每条补写行对照包括时间戳的全部 JSON。夹具覆盖跨模型映射、映射冲突、空映射、重复 ID、同名与异名结果、不同批次、来自中止消息的映射和穿插的 system 消息。证明针对传给 provider 的消息历史，模型生成结果、工具实际副作用、磁盘恢复和 SDK 发送响应各有自己的边界。

## Pi 默认会话的工具开始事件与文件记录

Pi 在进入普通工具批次前等待助手消息的 message_end 回调。固定版本的默认本地会话会将这条消息交给 SessionManager。对可成功序列化的 JSON 消息，written_intent_exact 证明文件最后写入的消息记录包含同一份完整助手消息。用分派入口的筛选条件从记录中读取工具调用，得到的调用对象、参数和顺序都与批次入口一致。证明以普通助手消息保持原角色、监听器正常返回为条件，覆盖流的两个正常返回位置。[批次与工具参数定理](PiSessionAudit.lean)

default_file_history 证明首次出现用户或助手消息时，写入器按顺序写出会话头、暂存行和当条消息，随后逐行追加。工具开始与结束事件只更新内存中的待处理 ID 集合。把其中一次通知加入历史，会话写入器的行与文件请求仍相同。这条默认路径没有请求文件或目录同步，因此从 JSONL 可以核对声明的调用，无法单凭它判定工具体已经进入或外部副作用已经完成。扩展自行写入及失败后的文件内容另需建模。[文件请求与消息构造器提取](extract-pi-session-audit.cjs)

对照从固定 Pi CLI 的默认会话选择入口启动，执行实际 Agent、AgentSession 和 SessionManager 的相关方法。87 段事件历史核对了内存行、文件请求、读回行和两个调用 ID 的待处理状态。另有 240 种批次判定组合运行真实的流式消息与主循环，在批次入口读取新建或已有的 JSONL，逐字段核对完整消息与工具参数。夹具覆盖部分输出、迭代结束、重复调用 ID、截断、空调用和文件操作失败。模型流由夹具提供，观察止于批次入口。[源码对照](pi-session-audit-compare.cjs)

## Pi 嵌套调用记录的完整性

工具通过 `ctx.executeTool` 发起子调用时，Pi 先在内存登记开始，再等待执行。子孙调用共享记录器，完成回调持有开始时的记录对象。父工具结果的 `message_start` 取出该父 ID 当前绑定的快照，移除绑定，并把快照挂到结果消息上。公开 ID 可以复用。在不同记录器之间，一个迟到的完成回调只更新它原先持有的记录器。[调用归属](PiNestedReceipt.lean)

对普通、可成功 JSON 序列化的参数，只要取到了快照，`complete = true` 当且仅当该记录器至此最多开始过 256 次调用、每次参数 JSON 至多 8192 个 UTF-8 字节、参数合计至多 32768 字节，且每次开始都已收到对应的完成结果。返回工具错误也算完成。错误文本最多保存 500 个 UTF-16 码元。定理按发生次序区分调用，因此允许相同 ID 和逆序完成。[记录器定理](PiNestedAudit.lean)

在已开始写文件的普通会话中，若结果消息携带取出的快照到达 `message_end`，写入计划会追加带有该快照的父消息。这里假设事件之间没有其他监听器改写待写的消息对象。差分检查运行固定版本的记录器、事件处理器与会话写入器，回读临时 JSONL 文件，其中包含子调用在父消息取快照之后、写文件之前才结束的情形。证明范围止于写入请求，掉电持久性、外部工具的实际副作用和计费合计另需证据。[原版对照](pi-nested-audit-compare.cjs)

现已把父消息自身的生成和传递接入证明。抽取器读取 Pi 的 `createToolResultMessage` 构造器、`emitToolResultMessage` 中两次等待的事件及其消息对象、会话处理器用于取快照的字段。开始回调返回时，文件请求序列与进入前相同。对于已开始写文件的会话，两次回调均成功时，写入器恰好追加一条结果。读取该 JSON 行的 `message.nestedCalls` 可以反推开始时按该结果的 `toolCallId` 选中的记录器及其快照；调用在两个回调之间结束或记录器重新绑定均不改变该行。定理假设监听器保持消息字段，单独更新的 usage 取其实际赋值。原版对照串接了结果构造器、发布器、Agent 的事件分发、会话处理器和 JSONL 文件，覆盖在开始回调后中断、复用父 ID 及子调用迟到的情形。[从父结果追溯到记录器](PiResultPublication.lean)

## DSH 默认 Web 请求主体的来源

对要求身份的 HTTP 路由，default_http_credential 给出从默认 token 提供方到路由处理器或资源处理器的判定条件。浏览器凭据通过时选定该提供方已经持有的浏览器 Peer；否则重新检查 API 凭据，用通过验证的 operator ID 查当前注册表，交付命中的对象。两处认证可以在不同时刻读时钟。两种凭据都检查受众、签名比较结果、签发与到期时间以及最大有效期。服务端还要接受该请求来源，请求和 Peer 在各自的检查点仍然存活。比较以 Peer 实例身份为准。[组合定理](HostAdmission.lean)

registry_identity 对任意长度的验证器注册快照证明，只能返回第一个通过验证且在返回时仍登记的活跃 Peer。验证期间的撤销、取消和较早验证器抛错都有各自的分支。匿名路由在此钩子处允许通过时不分配身份。抽取器把生存期、准入与时间判断交给 LemmaScript。Lean 适配有序注册表、同步回调和实例身份。URL 规范化、信任来源计算、编码与 JSON 解析的形状检查以及 HMAC 运算由底层实现提供，时间运算限于精确可表示的整数区间。密码算法的安全性、升级后的传输和完整网关路由另行验证。[提取器](extract-host-admission.cjs)

离线对照执行真实的认证注册表、Host 授权钩子和 HTTP 交付函数。两套独立的内存测试实例经原装入口签发浏览器或 API 凭据，用真实签名校验核对受众、到期边界和 API 注册状态。其他夹具检查注册变动、回调错误、取消、相同公开标签的不同对象及响应前断开。测试不绑定端口。[源码对照](host-admission-compare.cjs)

## 从 DSH Web 身份到普通 RPC 接收器

默认 Web 服务把 `/api` 挂为需要认证的前缀。对照从实际 Web 处理器开始，经认证钩子、请求体缓冲、共享路由表与原装 Zod 信封解码器，直到网关开始查找接收器。精确路由需要路径和 HTTP 方法同时命中，并且实际 Peer 是 owner。注册表会在请求体读完后重新查询，因此缓冲模式选择时和分派时可以命中不同登记。普通 RPC 还要求解码后的方法与 URL 端点一致。分派交给网关的是同一个 Peer 和 payload.args，资源策略读取的是描述符验证后的参数。[路由和接收器定理](HttpRouting.lean)

extracted_selection_eq 把两层 fetch 处理器的有序分支和提前返回从 TypeScript AST 提取后交给 LemmaScript，证明生成的选择器对所有模型输入都等于规格使用的路由判定。required_receiver_lookup 将它接到 Web 身份和网关资源策略定理。结论止于查找接收器的入口。URL 和请求头规范化、插件中间件是否放行、精确可表示的字节计数、登记表读数、具体严格字段解码器的返回值属于模型边界。事件结果有独立处理路径。[提取器](extract-http-routing.cjs) · [源码对照](http-routing-compare.cjs)

## DSH WebSocket 身份与逻辑流

默认 Web 网关将 `/api/remote.mux` 登记为需要认证的升级路由。浏览器凭据或 API 凭据选中的 Peer 经过升级中间件、握手与生命周期登记后，由每条连接的 opener 捕获。普通流打开时重新检查这个 Peer 是否存活，解析端点和参数，再由同一 Peer 的策略决定是否开始查找接收器。事件订阅使用单独的入口。[身份与权限定理](MuxAdmission.lean)

每条物理连接各持有一张按流编号索引的表。对任意有限交错历史，固定某连接的初始表和发给它的事件序列，其他连接上的变化不影响它分派下一条消息的判断，也不改变该连接传给收件箱的流编号、值和顺序。模型区分省略的值与 JSON null，观察点在收件箱检查容量之前。取消和半关闭会向该流传递通知，表项在 pump 完成时删除。这里观察的是入站分派和结算；下行数据、服务内部共享状态和整个连接关闭后的处理另计。

[提取器](extract-mux.cjs)从 TypeScript 闭包的形参和调用实参生成 Lean 的身份绑定，通过 LemmaScript 生成中间件条件，并校验固定源码中独立建表和查表的位置。JS 异步执行在这里按实际回调顺序建模，外部握手成功与 scope 注册成功作为输入。[源码对照](mux-compare.cjs)运行真实升级回调、普通请求解码、网关策略、连接管理与帧分派，用内存载体、可控结算和可记录投递的收件箱观察两条连接。Lean 与全部 TypeScript 执行之间的翻译正确性仍须独立验证。

## DSH 事件订阅和下行通知

默认网关的 `$events` 将订阅绑定到发起它的 Peer。打开时检查 Peer 存活且允许应答；异步生成器开始执行时检查空的 args 和已登记的事件源。它从 UUID 生成器取第一个尚未被用作客户端 ID 的值。这个结论针对能取到空闲 ID 的有限前缀。客户端在登记时记录主体及其 owner 身份。[订阅与通知定理](EventFeed.lean)

对于已通过事件名称和 JSON 形状检查的广播，owner 订阅能收到完整通知。普通成员需先从事件参数得到有效资源，再针对该成员、事件名和每个资源通过策略。若任一项被拒，网关跳过该订阅。证明区分首次调用 queue.push 和队列迭代器实际产出消息。缓存队列普通关闭后仍可排出已有通知；载体、订阅源或 Peer 的取消已反映在合并信号时，队列即使还有数据也停止产出。首次 ready 帧由生成器单独发出。观察止于生成器交付，后续网络写入另计。

[源码提取器](extract-event-feed.cjs)提取广播分支、动作名称、队列读取条件，并核对身份及入队位置。[差分对照](event-feed-compare.cjs)执行原装生成器、事件资源解析、策略、队列和 deque。测试对比两个同标签成员和一个 owner 分别收到的值，在入队与生成器恢复之间分别取消三种生命周期。模型固定一次广播所观察到的资源读取结果、策略读数与 JSON 值，假定同步回调未原地改写消息参数或使遍历异常中止。UUID、调度和宿主生命周期作为外部输入。

## 从通知授权到客户端读值

服务端 pump 将源迭代器交出的值和本次 streamId 一起编码。每条物理连接有独立的 promise 写队列。已编码的帧按次序到达 socket 状态检查，只有当时仍打开的连接会调用 WebSocket.send。一次写入被拒后，后续帧仍能轮到自己的状态检查。[写顺序与连接隔离](Downlink.lean)

客户端接收器检查消息来自当前 socket，按解码出的 streamId 查找本地迭代器。item 的值经收件箱 FIFO 到达迭代器，yield 前再次检查取消信号。对有缺省值和显式 JSON null 的两种消息分别证明了 item 的结构往返。[提取器](extract-downlink.cjs)从服务端的实际对象字面量生成 Lean 构造器，保留缺省 value 的语义；从客户端接收器生成 LemmaScript 路由阶段，并核对入队、出队和 yield 的源码位置。

read_authorized 量化 ready 后的任意有限操作历史，允许任意多个广播积压、取消、写失败与其他流共享写队列。对保持普通成员身份的订阅，若某个实际写出的包原样到达客户端，且其他生产者的 item 只路由到别的迭代器，那么该迭代器观察到的值必来自已发生的某次广播；当时对事件所涉及的每个资源都有授权。取截至某次写入的前缀，便可限定授权发生在它之前。对照还覆盖先入队、后取消的次序：取消会阻止事件生成器继续给出缓存通知，已交给传输层的帧仍按写队列的规则处理。[任意历史的定理](NotificationTrace.lean)

[离线对照](downlink-compare.cjs)让固定版本的服务端和客户端通过内存 socket 收发真实序列化文本，执行两端的流管理、JSON 解码、事件策略、收件箱与客户端 open 迭代器。测试覆盖两条连接复用流编号、不同授权结果、积压期间撤销或取消、失败的写回调、关闭和终止帧。证明针对 JSON 数据的解码值和对象实例的路由，外部网络是否送达、字节完整性、回调何时运行及公平性由环境提供。对照使用可控的完成回调和 UUID，不启动网络服务。

### Pi 工具授权怎样约束实际执行

SDK 在没有工具配置覆盖时请求 `read`、`bash`、`edit`、`write`。Pi 把内置、扩展和 SDK 注册项放进同一张按名称索引的表。同名注册会替换之前的定义。`model_enter_authority` 证明模型发起调用时，进入工具体的定义就是查表命中的那一份，而且这个名称位于本次请求列表并满足激活条件。对嵌套调用，`nested_enter_authority` 使用轮到它执行时的注册表与曝光规则。例如曝光策略为 deferred 的工具可供嵌套调用，模型发起的调用仍需在当次可执行列表中找到该名称。这里观察的是执行器接收的列表；提示词里声明哪些工具另由会话管理。钩子运行期间再次改表，已准备的调用仍持有原定义。对照执行普通非虚拟模型的请求准备钩子，从会话工具表复制当次请求的工具列表。为 SDK 注入自定义请求上下文时，需要另外验证该上下文提供的工具。上述结论要求注册阶段同名策略读数稳定，调用期间工具名、调用 ID 和定义自身的执行方法保持稳定。[定理与数据结构](PiInvocation.lean)

`enter_iff` 给出进入工具体的充要条件，涵盖选工具、该定义的参数准备与校验、前置钩子、取消检查和上下文创建。钩子和工具体收到同一参数对象。若钩子修改对象字段，进入工具体时会看到修改后的内容。模型中的参数和定义编号表示对象身份，校验器和用户回调的返回结果作为输入。工具体内部的文件与进程操作不在这个定理的范围内。

[源码投影](extract-pi-invocation.cjs)检查固定 TypeScript 源码中的分支、参数传递、包装器及默认名称，再用 LemmaScript 生成 Lean 函数。注册表、列表和回调结果的组合由 Lean 手工建模。[离线对照](pi-invocation-compare.cjs)运行固定版本的会话、调度器、校验器和包装器，用记录调用的工具体检查实际进入的定义、调用 ID 与参数。用例包含参数强制转换、钩子拒绝或取消、并行任务准备后取消，以及嵌套请求排队期间替换或停用工具。运行该对照需要支持原生 TypeScript 类型剥离和 `Promise.withResolvers` 的 Node.js。

### Pi 批次中重复调用 ID 的结果归属

`occurrence_receipt` 按助手消息中过滤出的工具调用编号，从 0 开始。公开的调用 ID、工具名都允许重复。对接收端已完整处理的第 i 条结果消息，定理找到第 i 个原始调用和这个位置的定稿事件。消息中的 ID、工具名取自前者，details 和错误标志取自后者。这包括参数或钩子拒绝以及输出被截断后产生的错误记录。并行分派必须等所有任务定稿才开始发布结果消息。此前发出的 `tool_execution_end` 通知可以按完成次序到达。串行分派可在第一项结束后交付第一条结果。回调中断时，结果消息已交付的部分是按输入次序排列的前缀。[批次定理](PiBatch.lean)

恢复分析要求日志保留同一批次的助手消息及前 k 条结果，且重放时不改写 ID。助手消息被标为 error 或 aborted 时，转换器不会为其补记。对其余停止原因，`replay_of_prefix` 证明，未保留结果的调用中，只有 ID 未在前 k 条里出现过的那些才会收到合成结果。这解释了完整批次可以按位置对账，而重放时只数补记条数可能漏掉实例的原因。磁盘崩溃能保留哪些记录取决于实际写入保证。[文件写入定理](PiSessionAudit.lean)

[投影](extract-pi-batch.cjs)取自固定版本 agent-loop 的停止、截断、串并行分派条件及结果字段；三条条件经 LemmaScript 翻译为 Lean。异步部分手写了输入位置与 promise 的对应、按位置接收定稿、顺序迭代及接收端中断的语义。它依赖标准 Promise.all 按输入位置返回、调用对象的身份字段稳定，以及批次之间的边界可识别。[源码对照](pi-batch-compare.cjs)运行原调度器、真实钩子调用点与重放转换器，以内存模型流提供调用，以可控 promise 调换完成次序。在定稿处只读取原调用对象，用引用与输入数组对应；同时检查未加索引的结果消息。检查的字段是 ID、工具名、JSON 可序列化的 details 和错误标志。对照分别处理 details 缺省和显式 null。

### DSH 模型列表的凭据去向

API key 和账号 provider 在取得模型列表前，都把当前模型列表地址交给凭据服务。模型列表配置与凭据配置可以来自两次读取。即使两次之间切换了配置，只要目标与第二次读取的部署 origin 不同，凭据服务就不会读取该凭据。对 API key，远程目录只在官方 origin 且使用内置模型表时启用；账号 provider 从所配置的协议 origin 构造 `/models`。关闭远程目录时，本地模型发现还有独立的凭据可用性检查。[授权与设置定理](ModelListing.lean)

`default_key_request` 和 `default_account_request` 给出默认配置下交给 fetch 的地址、方法、重定向模式和完整应用请求头，分别把密钥和令牌追溯到实际读取的记录。请求没有正文。默认应用标识从固定版本的包信息生成，定理选取启动器没有设置标识后缀的配置。对任意数量的凭据查询、缓存失效、请求结算和清理，`sends_have_grants` 证明每次发送都有与其 URL、部署及认证类型一致的授权。同一缓存范围已有请求时复用该请求；过期代次的完成回调不能更新目录，本次刷新失败保留该范围内原来的结果。缓存范围使用源码生成的 URL 和认证头摘要，接收方定理无需假设哈希不会碰撞。

[源码提取](extract-listing.cjs)从两个 provider、目录缓存和传输层提取端点、认证类型、请求头、缓存及配置判定。标量条件经 LemmaScript 翻译，Lean 中按 Promise 回调的实际执行顺序组合状态变更。URL 解析、凭据存储、SHA-256 和网络调度作为外部操作。这里观察的是实际发送与结算，无论查询在等待期间是否被取消；源码在检查调用方取消信号前即可开始读凭据。

[差分检查](listing-compare.cjs)运行固定源码的配置解析、provider 的 connect 回调、真实凭据选择、目录缓存和 GET 构造。它覆盖两次配置读取不一致、并发首次加载、换凭据、旧请求后完成、失败保留、时钟回拨、到期边界及关闭。重定向对照使用 Node 自带的 fetch 和内存传输，不连接外部主机。检查五种重定向状态及普通成功响应。Lean 采用 Fetch 标准对 error 模式的规定；操作系统、代理和 TLS 的实现位于该定理边界之外。[WHATWG Fetch，HTTP fetch](https://fetch.spec.whatwg.org/#http-fetch)

### DSH 默认模型推理的凭据去向

模型推理和模型列表的授权参数不同。对原装部署，两个 DeepSeek provider 都把 `https://api.deepseek.com/anthropic` 交给凭据服务；实际推理请求发送到 `https://api.deepseek.com/anthropic/v1/messages`。在一次授权成功后，适配器可以因文件处理而重试。对任意有限的尝试序列，每次 Messages POST 都使用同一授权对应的头、相同的默认端点及 `redirect: 'error'`。API key 可追溯到配置选择的存储引用；账号令牌可追溯到已通过签发来源检查的账号记录。[推理定理](Inference.lean)

提取器读取固定源码中的默认地址、版本路径处理、推理后缀、HTTP 方法和请求字段，并检查两个 provider 的授权回调和适配器的调用顺序。对这一固定地址，提取时使用 Node URL 处理路径；循环、头合并与发送轨迹在 Lean 中建模。差分从 `stream` 以及 `prepareCall` 返回的 stream 分别进入真实适配器，比较完整应用层请求头、正文、URL、HTTP 方法、重定向模式和发送顺序。覆盖 2 个入口、2 种凭据、11 种结果，包括授权失败、准备期间取消或撤销、文件回退、首次陈旧文件响应和连续两次陈旧文件响应。真实 RequestFiles 只允许第一次陈旧文件响应触发重试。Lean 证明单次适配器请求至多发送两个 Messages POST；上层另起的请求单独计数。序列化器、扩展、文件服务和网络以可控输入驱动。定理中的正文是扩展准备好的载荷；证明范围截至 Messages 的 fetch 调用。[源码投影](extract-inference.cjs) · [差分入口](inference-compare.cjs)

### DSH Files API 的凭据、上传正文与清理范围

使用原装推理配置时，模型适配器把此次授权的请求头和连接地址一起交给 `RequestFiles`。遇到需要上传的图片，文件存储用这份连接创建 Files 客户端。对从该授权构造的客户端，Lean 证明四种操作的接收方都是 `api.deepseek.com`，重定向模式为 `error`。API key 取自配置的引用，账号令牌取自通过签发方校验的记录。文件客户端用 `Headers.set` 写入凭据，模型包括字节范围检查、空白规范化和非法头值拒绝。查单个文件与列目录使用两套不同的百分号编码规则。模型保存传给 fetch 的 URL，并从固定的 HTTPS 前缀中提取 authority。[文件传输定理](FilesTransport.lean) · [Fetch 头值规则](https://fetch.spec.whatwg.org/#concept-header-value) · [URL 序列化规则](https://url.spec.whatwg.org/#application/x-www-form-urlencoded-serializing)

D2 的可观察量包括是否发送，以及请求的 URL、HTTP 方法、逻辑正文和重定向模式。在文件输入相同、两份凭据的头值有效性相同时，这些可观察量相同。逻辑上传表单保留字段、图片字节、文件名、媒体类型和到期秒数。随机 multipart 边界、代理、底层网络和响应错误文本在该定理范围之外。JS 数值分页上限取其公开的字符串转换结果。对不合法的 UTF-16 文件 ID，模型记录编码失败；表单字段和游标接收宿主转换后的标量字符串。[源码提取](extract-files.cjs) · [差分执行](files-compare.cjs)

对 `reclaimOldestOwned`，模型逐页筛选文件名、按时间稳定排序并保留至多 count 个候选，然后按序尝试删除。读取中断时不会进入删除循环。每个已尝试删除的 ID 都可追溯到列表中的一条匹配记录；删除出错时，那次失败的尝试也计入上界。若分页状态和每页的匹配记录相同，更改其他文件不会改变尝试删除的 ID 及顺序。这里“匹配”的源码依据是文件名前缀 `dsh-`。要证明文件确由某个会话或用户创建，还需要服务端可信的所有权证据。[清理定理](FilesCleanup.lean)

源码对照从两种内置凭据的真实授权路径经过模型适配器到达图片上传，并从 Files 客户端入口覆盖四种操作。文件索引、预处理后的图片、时间和服务端响应均由本地夹具提供。单独对照缓存命中、需要上传和竞争提交后的重复文件清理。分页清理另覆盖同时间戳、提前终止的游标、空页、列表中断和删除中断。

### 原生工具审批从日志写入到崩溃恢复

原生工具走 ask 分支时，审批服务在入口保存本次会话对象。它先为这次问题生成 UUID，将工具名、可选的 callId 和 reason 写进 `approval/asked`；等待答复后，向原会话写入带同一 UUID 和结果的 `approval/decided`，然后返回结果。若 asked 的序号是 n，中间有 k 条同会话记录，decided 的序号为 n + k + 1。允许进入工具体要求两次写入都提交，结果为 `allowed-once`，后续 guard、注册和取消检查也通过。UUID 抽取、会话对象身份与外部答复均作为输入。全局 UUID 唯一性仍取决于生成器。[审批日志定理](ApprovalLog.lean) · [源码投影](extract-approval-log.cjs)

原装 checkpoint 策略在顶层原生工具的 tools/execute 钩子里等待会话 flush。同一个 JSONL 写句柄按顺序接收该会话记录时，把审批服务、工具入口和写队列定理组合，可以确定已确认批次中的完整顺序：原有积压、此次 asked、中间记录、此次 allowed-once 决定、其后至检查点的记录。所有相关批次都完成写入和文件同步。POSIX 首次发布还要求链接与目录同步成功。两条审批记录可以位于不同批次；通过 flush 的断言只适用于有写句柄参与的路径。磁盘崩溃后保留哪些字节仍取决于文件系统。[审批与磁盘收据](ApprovalCheckpoint.lean)

重新打开不平衡的日志时，修复器先补工具结果，再按 pending 集合的插入顺序补审批取消记录，随后处理收件箱、步骤和回合。对任意审批 ID，只有最近的回合标记为 start，而且逆序遇到的最近一条相关记录是对该 ID 的 asked，才会补一条 cancelled。相关记录包括这个 ID 的 asked 或 decided，以及回合开始或结束。一个 ID 最多补一次，非审批记录不改变该判定。若答复已产生而 decided 在提交前失败，不同的答复会留下相同的服务日志和相同的恢复证据；这条 cancelled 只表示恢复时缺少决定。工具调用 ID 和审批 UUID 是两个字段。恢复器按审批 UUID 跟踪未结问题。[恢复区间](ColdRestore.lean) · [待结算 ID 的充要条件](ApprovalLog.lean)

源码对照执行真实审批服务、工具分派、会话 commit 和冷恢复函数，包括相同公开 callId、同会话和跨会话并发、答复顺序反转，以及部分修复后再次恢复。磁盘对照执行原装检查点和 JSONL 写入器，使用内存文件系统的可控写入、同步和链接回调。覆盖两个审批记录分开刷盘、缺少决定、同步等待或失败和其他 flush 监听器拒绝的情形。[会话与恢复对照](approval-log-compare.cjs) · [审批到刷盘对照](approval-checkpoint-compare.cjs)

### Pi 项目信任

启动进程先用启动目录读取设置。未指定会话目录参数和环境变量时，项目的 `sessionDir` 优先于全局值。若它缺失，则沿用全局值。信任策略读取 `globalSettings.defaultProjectTrust`，默认值为 `ask`。两者可能来自不同配置层，而运行时随后会按所选会话的工作目录创建另一份设置管理器。

`protected_project_discovery_requires_authority` 的前提是默认策略、无扩展给出信任决定、无启动覆盖、目标目录无缓存，并且启动与决定时两次探测均发现受保护资源。此时两趟加载中第一趟关闭项目信任，第二趟开放项目资源须满足已保存肯定决定，或无既存决定且用户在 UI 中明确同意。若第二次探测时资源已消失，则采用当时保存的决定，缺省为真。已缓存的同目录决定直接生效，包括拒绝。持久存储从当前目录逐级向根查找，每层按键顺序跳过空值，取首个布尔决定。当前目录的拒绝会盖过祖先的允许。资源探测覆盖当前目录下八个受保护条目以及祖先的项目技能目录，并跳过用户自己的技能目录。关闭信任时，包管理器跳过四类项目目录的自动发现，系统提示与追加提示的查找也跳过项目路径，仍可回退到全局提示。

交互重载有独立的持久化规则。启动时无显式覆盖且未发现受保护资源才为该会话目录设置标记。重载检查时，标记必须匹配当前目录、当前管理器已经信任项目、此时已有受保护资源、存储读取成功且没有既存决定。此时成功写入才返回已保存。既存的肯定或否定决定都会阻止写入。目录判断采用源码的字符串相等；该重载定理观察存储 API 返回值。后续的[信任文件定理](PiTrustStore.lean)覆盖互斥写入成功后的保存历史与下一次启动读取的决定。

差分直接运行固定源码的设置管理器、信任决策、重载顺序、自动发现与两种提示查找。设置存储和目录枚举使用内存输入，扩展加载的观测点在进入扩展代码前。Lean 对有效字符串目录在归一化后的取值、作用域和决策分支给出定理；文件系统路径解析、用户自定义扩展、自带上下文文件及 OS 权限在本组定理范围之外。[定理](PiTrust.lean) · [源码投影](extract-pi-trust.cjs) · [差分](pi-trust-compare.cjs)

### Pi 扩展加载

默认本地启动没有额外 CLI 扩展路径或内联工厂。包管理器先按原始路径保留首条登记，按资源优先级稳定排序，再按文件系统路径键保留首条，最后由加载器筛选启用项。同一键排在前面的禁用项可以挡住排在后面的启用项。预加载跳过内置扩展。正常加载按名称排除禁用的内置扩展，并跳过预加载已经成功或报错的路径键。命中内置名称时只调用注册表中该名称对应的工厂。文件路径则经加载时的归一化传给模块缓存，未命中时用当前解析出的路径调用动态导入器。

`launch_import_authority` 连接了从信任决策到顶层动态导入的两趟加载。假定默认全局配置、无额外信任覆盖或扩展信任决定、没有该目录的缓存，且两次资源探测均发现受保护资源。对任意项目包和显式项目路径的展开结果、任意候选排列与缓存，若某次实际发起的导入无法由用户级候选或默认内置候选解释，则需要已保存的肯定决定，或没有已保存决定时用户当次同意。未获信任时改变项目声明和自动发现列表不会改变提交的路径。用户配置可以自行指向项目文件，目录名称本身不能确定授权来源。

源码对照执行设置管理器、信任决定、包管理器的本地文件来源、两趟资源加载、文件与内置分派以及模块缓存。主定理把包展开结果和路径解析抽象为输入。单次模块定理允许异步导入期间缓存代际改变，并验证过期令牌无法把结果写回缓存。批量导入定理固定一次加载中的路径解析函数、缓存代际和按路径给出的导入结果。动态导入器、扩展内部的依赖导入、第三方代码副作用和磁盘文件身份在验证边界之外。[Lean 定理](PiExtensions.lean) · [源码投影](extract-pi-extensions.cjs) · [差分入口](pi-extension-compare.cjs)

### Pi 的 DeepSeek 推理凭据

范围为 Pi 内置目录声明的 `deepseek-flash` 和 `deepseek-v4-pro`，默认 CLI、普通 API key 认证、无自定义 headers、扩展请求处理器、Fetch 或 SDK 环境配置覆盖。固定地址结论要求运行时实际选中的描述仍使用内置 baseUrl 及默认请求头。CLI 支持较新的远程目录和已缓存目录覆盖同类型、同 ID 的条目。目录选择定理给出后写条目的优先级。离线恢复时，先检查缓存时间，再按 provider 和聊天类型过滤。如果缓存时间小于或等于内置时间，任意缓存内容都保留内置地址。如果缓存可用，则每次携带认证头的请求都使用 SDK 对实际选中条目的 baseUrl 构造的地址。定理以 SDK 的 URL 构造函数为参数，差分运行锁定的 SDK 检查实际 URL，包括重试。此结论针对普通 API key、相同聊天适配器和默认请求头。凭据存储按 provider ID 查询。非空存储密钥优先，记录缺失或密钥为空时尝试 `DEEPSEEK_API_KEY`；若存储读取报错或记录类型不受支持，则停止。CLI 经 ModelRuntime.streamSimple 进入 prepareRequest，按所选 provider 解析凭据并交给适配器。无扩展处理器时，SDK 的请求头和正文回调原样返回输入。SDK 将认证头交给 Headers 规范化，合法值随 `POST https://api.deepseek.com/chat/completions` 发出。SDK 内部重试数为零。Pi 的每次外层重试重新调用同一客户端和请求参数，定理对任意自然数重试额度成立。

`all_retries_and_redirects_bind_credential` 将已选凭据接到默认 Fetch 的重定向循环。对获准继续的 HTTP(S) 请求，只有协议、主机和有效端口都相同才保留认证头。一旦删除，即使后续返回初始源也不会恢复。新的 Pi 重试可在初始地址重新附上凭据。同源 307 可改变路径、保留方法与正文。对请求体，投影检查构造参数的函数和接收完整 options 的辅助函数，提取可读的七个选项字段。固定公开的转录、模型、这些字段、兼容设置和缓存输入，替换认证密钥不会改变 JSON 正文。转发记录的数量和公开字段还以相同的外部响应、退避和取消结果为前提。

差分运行 Pi 的鉴权与请求构造代码、锁定的真实 SDK，以及 CLI 安装的 Undici Fetch。转录转换和采样解析提供公开输入，网络响应来自禁用外部连接的 MockAgent。对照包括存储拒绝、请求头校验失败、重试配额、跨源后返回、同源端口规范化和 20 次重定向上限。Lean 将 WHATWG URL 解析及后续网络准入作为边界，属性针对请求目标源；DNS、代理、TLS 对端、第三方 SDK 钩子与服务端行为需独立验证。OAuth 表单不在本组的 bearer header 结论中。[首跳与重试](PiDeepSeek.lean) · [逐跳传输](PiRedirect.lean) · [SDK 差分](pi-deepseek-compare.cjs) · [Fetch 差分](pi-redirect-compare.cjs)

### DSH 新会话的默认权限从哪里来

设置页在 `permission` 命名空间针对 `defaultPreset` 提交一次带修订号的路径写入。覆盖范围包括直接经 settings/update、replace 和 mutate 写入或移除这个字符串，以及仅包含此字段的有序编辑。在这些参数上没有会话或工作区资源，网关使用全局资源和各自的动作名。控制器原样传递请求中的修订号，表单服务在配置编辑器取得锁、重读配置后比较。省略修订号是源码支持的无条件写入，仍须通过网关授权。[设置证明](DefaultPreset.lean)

对任意串行化的编辑历史，Lean 证明决定该字段的是最近一次获准、生效、对字段有赋值或清除效果的操作。原装配置的继承层省略这个字段。移除后，新会话按部署推导默认预设。读到显式名称时，初始化器要求名称在配置表里，依次写下名称、该行沙箱模式及审批策略。未知名字会使此次新会话初始化失败。对初始值与选中值不同的情形，定理把三条记录与获授权的来源写入关联起来。保持其余检查读数相同，删去任意数量的网关拒绝请求，新会话的权限记录完全相同。这里的来源指通过检查的请求，权限事件本身没有保存操作者身份。已有会话的恢复继续由原有权限重放定理覆盖。[预设重放](Presets.lean)

配置编辑器先写入候选文档，然后请求 Loader 应用。应用失败时，它尝试写回先前读取的文档，写回成功后才请求重新加载旧配置。进入回滚后即使两步都成功，编辑本身也向上层报告失败。配置已经生效后，控制器的脱敏结果读取还可能失败。定理分别检查文件写入参数和成功生效的历史。对照运行固定版本的网关、控制器、表单写入、配置编辑器、YAML 解析器和新会话初始化函数。修订号由真实的 describe 从观察到的配置快照生成。还运行了两个共享旧修订号的并发写入。第一次编辑改变快照且计数小于 2^53 时，后取得锁的请求读到新修订号并被拒绝。文件、锁、Loader 和单条目的配置合成由内存夹具提供。底层原子写入、进程崩溃、外部改写配置和 Loader 部分应用的后果需要单独验证。[源码对照](default-preset-compare.cjs) · [编辑器对照](default-preset-editor.cjs)

### DSH 设置页的密钥、修订号和订阅通知

原装 `dsh web` 的 `web-search-deepseek` 设置表包含七个可编辑字段。对完整、合法的普通配置对象，已建模 `settings/describe` 的搜索设置行和 `settings/update`、`replace`、`mutate` 成功返回的同一行。结果包括命名空间、表单元数据、三个配置层、字段是否已设置和修订号。表单元数据从固定源码的七个字段及其默认值构造，包含 Schemastery 对象和叶子的引用 ID。模型以当次分配器起点为输入，在 ID 可精确表示的范围内与真实序列化比较。`apiKey` 从当前、继承和用户层的值中都移除，只有当前层贡献 `secrets` 中该字段的 `set` 标志。`apiKeyEnv` 是可公开的凭据引用名。原装 `deepseek-account` 的请求头虽然标为秘密，其设置 schema 没有 volatile 字段，因此整个账户行不进入此设置响应。[设置视图定理](SettingsView.lean)

给定同一修订号、键的存在状态和公开输入，三个层中的密钥可以分别替换。跨任意有限读取历史，如果对原始配置中的密钥始终使用同一个单射替换，就会保留每次“配置是否变化”的比较结果。Lean 证明此时可见的设置行、修订号和更新通知保持相同，覆盖移除、重复缺席和重新出现。单独改变一次密钥时，若原始配置因此变化，即使其它公开字段不变，也会产生 `settings/document-updated` 通知；计数小于 2^53 时修订号加一。该事件携带命名空间和修订号。对普通订阅者，网关必须在全局资源上允许 `event:settings/document-updated` 才会入队。[通知授权定理](SettingsNotice.lean)

字段、类型、静态元数据和变更通知分支由源码 AST 提取并交给 LemmaScript。三个配置层的投影、修订状态迁移及订阅可见性在 Lean 中组合。差分运行固定的 Cordis 配置解析、Schemastery、公开表单投影、脱敏器和设置控制器，对比完整响应，也将同次源事件送进真实的转发白名单、事件队列和订阅者权限检查。配置编辑和宿主事件分派在内存中运行。证明以普通 JSON 配置的有序序列化相等关系、同一公开调度与其它命名空间输出为边界。设置写入错误文本、任意插件的动态 schema 及配置文件本身的读取权限另计。[设置源码对照](settings-view-compare.cjs) · [订阅源码对照](settings-notice-compare.cjs)

## DSH 的搜索结果、错误和回放元数据

固定版本的默认本地 Web 部署中，选中 DeepSeek Messages 搜索提供方并成功取得认证信息后，可以从请求日志和 fetch 一直跟到单查询 `web_search` 工具返回给执行器的结果。Lean 的 `key_substitution` 量化两次发送各自的认证头和网络实现。只要凭据类型、公开配置与查询、回调可用性和调度相同，两次真实发送观察到的响应与中断状态相同，日志、账号失效回调是否被调用、模型文本、结构化结果、错误分类和回放元数据就相同。成功路径包括引用摘要回填、按 URL 去重、结果数截断和模型文本渲染。[模型与定理](SearchResult.lean)

HTTP 错误可能把服务端返回的详情原样呈现给模型，网络异常也可能公开异常文本。定理把它们作为外部输入。账号收到 HTTP 401 且带有失效回调时，DSH 即使在读取错误正文时取消，也会尝试一次失效回调。中断仍决定最终显示的错误。回调成功与抛错都走原有 HTTP 错误处理。[固定源码的分支和文本提取](extract-search-result.cjs)

差分执行从真实工具注册、参数及输出 schema 校验开始，使用原装 `resolveOptions`、搜索提供方、Web 服务、工具执行器正文分派、渲染与错误归一化。fetch 和授权服务在内存中返回预定响应与合成凭据。三种凭据来源、两份密钥、十九组响应及中断组合共 114 次，分别核对日志与失效回调、以及完整工具结果对象。该结论覆盖已进入工具正文的单查询、符合上游类型的响应和 Unicode 标量文本；多查询的扩展见下一节。插件后处理、外部网络对密钥的保密义务仍待验证。[原版 TypeScript 差分](search-result-compare.cjs)

## DSH 多查询搜索的秘密与并发顺序

同一次 `web_search` 可以有多个查询。工具先对原始查询数组检查数量和空白，再按原始次序去除完全相同的查询。每个查询可以独立取得凭据、写请求日志并发送。多查询任一项失败会取消同批兄弟请求，工具等待所有项结束再返回最先处理的失败。全部成功时按“结果排名、原始查询顺序”交替选取来源，保留同一 URL 首次出现的字段，再应用整批结果上限。因此调换成功完成的顺序不影响模型文本；调换两个不同失败的先后可以改变模型收到的错误。[批次定理](SearchBatch.lean)

`batch_key_substitution` 允许每个已受理查询分别换密钥。前提是同一查询的凭据类型相同，两边在实际发出的请求上有相同的外部响应及中断观察，并且有相同的记录、完成调度。在这些条件下，每个调度前缀上的启动查询、请求日志、已完成查询的账号失效调用、首次批次取消原因、工具结果是否就绪及其完整内容都相同。网络收到认证头。执行器在进入工具前已收到取消时直接返回 ABORTED_BEFORE_DISPATCH，零查询启动。已进入工具后，成功的搜索即使忽略了取消并返回，执行器也会在返回处把成功替换为 ABORTED；已分类的 WebError 会保留。证明还包括参数拒绝、在等待正常授权时被取消和已派发的成功与错误。授权服务自身报错、后续插件改写、计时侧信道仍在范围之外。调度顺序及外部响应是定理的输入；JS 的事件循环和网络栈没有翻译成 Lean。

差分执行调用真实的 `defineTool`、`runSearchQueries`、Messages 搜索提供方与工具正文分派。通过内存门闩分别控制授权与 fetch 完成顺序，对照包含中间状态的完整历史。用两份合成密钥分别走 API key 和账号分支，覆盖倒序授权、交错完成、首个失败、后续账号 401、兄弟请求在等待授权时被取消、工具进入前和执行中的调用者取消、重复查询、非法输入和合并截断。60 组历史共核对 252 个可观察状态。[并发差分](search-batch-compare.cjs)

## DSH 工具执行后的策略、最终结果与通知

`ToolExecutionPipeline.complete` 接收正文或调度阶段产生的候选结果。对于 `post-result`，它先调用内容投影，再处理 `tools/post-execute` 的决定，检查调用者取消，运行内容终结器，最后把同一份结果交给 `tools/result` 观察者并返回。对于 `final-result`，它直接进入终结步骤。工具名和 callId 会进入失败观察者的警告日志。[Lean 定义与定理](ToolCompletion.lean)

内核接受策略决定时，可以只改展示内容而保留机器可读的值、原错误及元数据。替换成功值要重新解析工具定义、验证 schema、渲染内容和生成元数据；失败结果不能通过该分支改为成功。策略阻断时，旧值、原错误、元数据及正文附带的上下文被移除，阻断反馈、显式错误信息和阻断策略自己提供的上下文组成新结果。`block_completion_independent` 证明两次执行只要得到相同阻断决定，后续使用同一个终结器，就得到相同最终结果。这一结论允许旧结果和取消状态各不相同。终结器本身可以改写展示文本或抛错。

`search_key_substitution` 把多查询密钥替换证明接到了执行器返回的结果、各观察者的结果参数和按观察者归属的警告信息。它要求两次运行中的插件及回调对相同输入表现相同，包括其外部状态对返回内容和报错的影响。观察者还会收到执行上下文；该定理只刻画结果参数及已结算的警告。通知机制假定事件分派和日志后端正常，无磁盘持久化结论。Lean 在此使用可无损复制的 JSON 结果，schema 校验、工具重新解析和自定义渲染的结果作为外部输入。原装中间件读取了哪些外部数据、溢写文件和其他插件副作用仍需单独建模。

分支优先级、取消判断、冲突错误、事件名与诊断文本来自固定源码的 AST，经 LemmaScript 转成 Lean。其余异步步骤按源码手译。[提取器](extract-tool-completion.cjs) 离线差分运行真实的完成、终结、重验和通知方法，比较整个返回对象、三个观察者收到的对象及警告；原版 JS 还核对引用相同和冻结状态。覆盖阻断、内容与值替换、失败的重验、回调异常、取消，以及四条从原装搜索提供方走到结果通知的调用。[差分执行](tool-completion-compare.cjs)

## DSH 默认溢写文件与模型展示

固定 base 同时装载 `spill-policy` 和 `spill-local`，内联预算为 12,500 个估算 token。对纯文本展示，每块价格是 4 加上 UTF-16 长度除以 4 后向上取整，所有块的价格相加。恰好达到预算仍然内联。顶层工具的普通 accept 决定使用下游选择的展示文本；block、替换 value、`read` 和嵌套的纯文本 post 钩子跳过溢写。PTC dispatch-log 使用自己的 sub-call ID。超限时，存储收到会话 header 的 ID、工具名、调用 ID、来源标签，以及按原顺序直接拼接的完整文本。[策略和存储定理](SpillStorage.lean)

本地后端从会话 ID 的 SHA-256 十六进制摘要取前 12 位组成目录，用 6 个随机字节和编码后的建议文件名组成文件名。根目录来自进程私有的临时目录。目录创建请求模式为 0700，文件以 wx 和 0600 排他创建。两个会话的目录相同当且仅当这 12 位相同。该规则无法对任意不同会话给出目录必然不同的保证。文件已存在时写入终止。打开时遇到 ENOENT 会用同一路径重新创建目录并重试。成功打开后即使写入失败也会尝试关闭；成功引用包含该路径和实际文本的 UTF-8 字节数。写入失败后可能留下的部分文件和崩溃后的持久性未建模。哈希、随机数、规范化的 POSIX 临时根目录和系统调用的返回值作为宿主输入；权限结论指源码请求的创建参数。[固定版本源码提取](extract-spill.cjs)

文件保存先于展示裁剪。保存成功后，纯文本路径为省略提示预估预算，按剩余预算分别截取首尾、保留完整 Unicode 码点，计算省略的 UTF-8 字节数，并生成可读的检索提示。对任意文本块和预算，Lean 证明保留的首段、省略的中段和保留的尾段顺次拼接可还原全部原始码点。即使提示本身超过预算，文件也已经保存，钩子会警告并保留原展示。如果预览成功，搜索结果的 `content` 会变短，结构化 `value` 与回放用 `meta` 仍保留原结果。密钥替换定理将已受理查询的外部响应、执行调度、下游普通 accept 行为和存储环境固定，证明请求、文件操作、预览和工具返回对象一致。该组合定理针对实际到达顶层 post 钩子、调用者未取消的搜索。图片定价与附件、启动清理和同一系统账号的其他读取入口另计。[展示与组合证明](SpillPreview.lean)

离线对照执行两个真实钩子、文本计价和裁剪、LocalSpillStore、原版文件写入函数。正常写入使用隔离的临时目录，核对文件原文、大小和 POSIX 权限。I/O 故障按步骤注入；同名已存在的测试直接检查真实排他打开保留原文件。另有三条从搜索提供方经工具执行器、post 钩子一直到最终结果的对照，其中两条实际产生溢写文件。[原版代码差分](spill-compare.cjs)

### DSH 默认本地溢写清理（D3）

固定版本的本地存储后端在激活时收集历史根和当前活动根，再次解析根，随后按会话目录扫描。默认期限为 30 天。提取器从 TypeScript AST 读取名称规则、POSIX 权限位、祖先条件、期限和去重条件，交给 LemmaScript 生成纯函数。Lean 手工翻译异步遍历和文件系统返回值，记录有序的 unlink、会话 rmdir、根 rmdir 调用。[源码投影](extract-spill-cleanup.cjs) · [模型与定理](SpillCleanup.lean)

- 对每次文件删除请求，定理给出入选的根、匹配名称的可信会话目录和实际枚举的普通文件，并证明观测到的修改时间严格早于截止时刻。时间用每毫秒相同正数个刻度精确表示。文件名和文件自身的 UID 均未参与年龄判断。
- 对 POSIX 有效 UID，解析根要求规范路径上的目录归当前用户且组和其他用户均不可写，各祖先观察均通过检查。当前根被识别后，去重保留其禁止删除根目录的标志，复查后同一身份继续受保护。读取根内过期文件和删除根本身各有独立条件。
- 差分调用固定版本的构造器、实际的根收集与清理函数，并用内存文件系统记录有序调用。56 组输入比较 112 个结果，覆盖精确到四分之一毫秒的期限边界、目录身份、活动别名、权限和 I/O 失败。额外的成对比较在临时目录中加入无关目录并改变其中的文件，完整清理操作序列保持不变。测试使用 POSIX 路径，Windows 分支仅对照在同一路径表示下的策略选择。模型依赖宿主给出的 lstat、realpath、readdir 和 rmdir 结果。并发路径替换、磁盘实际回收和同一 OS 用户下的逻辑会话隔离均超出这些定理的结论。[差分基准](spill-cleanup-compare.cjs)

### DSH 原生工具的审批重试（P2）

网关随机选择当前待答表里空闲的事件 ID，记录待答对象和投递到的客户端。Lean 为同一 ID 每次成功入表标记一个代次，用它代表 TypeScript 中待答对象的身份。客户端的答复只携带事件 ID。该代次供证明区分多次登记，未加入 DSH 的协议。[源码提取](extract-approval-lifetime.cjs) · [登记与交错历史定理](ApprovalLifetime.lean)

- 从空表出发，任意有限历史中的每次原生询问放行，都能找到保存同一工具、callId、令牌和参数快照的登记。所有放行使用的（事件 ID，登记代次）互异。结论允许多个审批同时待答、客户端断开后重新接收投递、取消和重新登记。
- 批调度取得一次准备结果后，经 Cordis 工具包装器的续调最多抵达一次原生工具体。结算后延迟、跳过或重排执行都保持这条上界。[续调与实际入口](Waterfall.lean)两次各自获准的普通重试可以有相同的工具名、callId 和参数。外部操作的幂等性需要工具实现提供独立证据。
- 模型复用单次答复鉴权、审批判定和原生分派模型。LemmaScript 翻译待答 ID 占用和取消时的对象比较，Lean 手工翻译 Map/Set 更新与异步生命周期。动作从一次 UUID 选择及上下文登记成功处开始。登记期间依赖对象身份；从客户端线上的 ID 无法推回某个历史代次。
- 8 组无外部副作用的源码调度包含 592 项生命周期观察、165 项载荷及调用观察。对照调用固定版本的审批服务、网关和原生工具流水线，检查每个前缀的待答客户端、被放行参数和次序。其中一组调度在准备后延迟第一条续调，核对实际进入工具体的顺序。[差分入口](binding-compare.cjs)

对固定版本的原生 `write`，从空表开始，每个成功返回的目标文件发布调用都可以追溯到登记时捕获的路径和正文。路径经初次解析及沙箱检查后交给文件系统。同一事件 ID 的同一登记代次在任意执行顺序中最多产生一次这样的发布。Windows 替换返回 ENOENT 可以再尝试重命名，只有正常返回的那次调用计入上界。两次独立登记仍可各自产生一次写入。[组合定理](ApprovedWrite.lean)

差分逐次比较 108 组工具执行的成功发布序列，运行原装写工具、沙箱、本地锁和原子写入控制流，用内存宿主提供各次文件系统返回值。覆盖替换失败后成功或失败的回退、提交后探测失败、清理失败、空正文和带空格的路径。定理观察目标调用正常返回。把它解释为磁盘实际修改次数，还需宿主的成功与失败准确反映修改结果。[源码差分](file-write-compare.cjs)

另有三组从审批请求一直执行到临时目录的差分。每组发起三次同名、同 callId 的批调用，使用各自的路径和正文。真实网关结算、批调度、Cordis 续调、写工具、本地路径解析、沙箱和原子写入在同一进程中运行。测试提供 workspace-write 策略和 createIfAbsent 意图，核对每次成功硬链接的执行令牌、登记代次、路径和回读正文，并检查整个目录的最终内容。调度覆盖审批后延迟执行、拒绝、断线重连、重复答复、ID 重新登记、取消，以及获准后遇到已存在文件。后者产生 FS_NOT_OBSERVED，保留原文件。13 项差分在该测试宿主上核对这些执行；它们不检验断电持久性。[调度](binding-compare.cjs) · [文件系统夹具](approved-write-disk.cjs)

`scheduled_receipt_iff` 给出双向条件。对任意审批登记结算历史，重排放行后的执行次序，每一条回执都恰好对应历史中的一次放行、一次原生工具体入口，以及该次写入中成功返回的发布调用。`scheduled_approvals_unique` 证明每个登记代次在这些回执中最多出现一次。宿主的文件观察按本次调度中的具体调用给定；改变调度后可以重新给出观察，两条定理均适用。[调度与发布定理](ApprovedWrite.lean)

### DSH 批调度、Cordis 续调与原生工具体（P1/P2）

批调度对一次准备结果按 kind 分支。dispatch 分支将本次执行对象交给工具流水线；流水线把原生工具体放在 Cordis waterfall 的最内层。每个真正收到 next 的监听器有自己独立的 called 标志，首调先写标志，再进入下一层。即使弱化对监听器的假设，允许持有 next 到以后才调、重复调、同一函数登记多次，对这一条调用链仍有精确的不变量：尚未使用的 next 个数加上已经抵达最内层的次数等于 1。Lean 对任意有限监听器序列和调用次序证明了这一点。[源码提取](extract-waterfall.cjs) · [守恒与组合定理](Waterfall.lean)

固定默认超时和会话检查点包装器，两者以任一顺序执行时均有工具体准入定理。顶层有 agent 的执行要求查询工具定义成功、有时限时 deadline 创建成功、检查点成功且随后未取消、工具体入口处未取消并找到定义。这一结论从一次正常的调度准备结果起算。底层 I/O 返回及信号读数由宿主给出。对一般监听器的证明从 Cordis 选出的回调及交给 waterfall 的内层函数起算；固定终端插件对 tools/execute 的 internal/dispatch 通知直接返回。业务副作用幂等及工具内部发起的新执行需另行建模。

差分运行实际的事件总线、批调度、原装超时与检查点监听器。346 组输入的 404 个检查覆盖作用域筛选、重复与延迟调用、两种包装顺序、检查点和 deadline 失败。另有两组从真实审批经批调度到内存工具体的调度，逐前缀对照登记身份，两组共 16 项对照，其中一组额外检查反序进入工具体的结果。[事件总线对照](waterfall-compare.cjs) · [审批到工具体](binding-compare.cjs)

### 从 DSH 模型批入口到工具体（P1、P2、O1）

模型回合取 assistant 消息中的工具调用，把原批次、所属 Agent、步骤 toolSet、信号和日志位置交给公共工具服务。服务先检查同批调用 ID，遇到第一个已见 ID 就拒绝整批，尚未选择执行器。每次成功交付使用当前作用域链上第一条注册；整条链都没有注册时才使用根注册。注销在原注册对象内清空执行器，因此父作用域即使还有可用执行器，也不能接手这条已注销的选择。旧注册的清理回调不影响后来装入的新实例。已经交付的输入由当时选中的实例继续处理。[公共入口定理](ExecutorEntry.lean)

对原装 base 和 Web 预设补丁，提取器核对根 native 注册及根 PTC 禁用状态，并遍历随 Web 提供的预设。ptc 预设挂载自己的 PTC 执行器，其他预设沿用根执行器。假设这些配置已成功装载、作用域链如所示，顶层执行要求整批 ID 互异、该位置存在、执行器允许此工具名，并且该调用自己的预策略允许或获得有效审批，随后通过守卫、取消及工具体入口检查。PTC 顶层只接受 run_code。程序内的子调用另执行一次 prepare，只有该子调用进入 dispatch 分支才交给共享工具管线。对已经调度的任意有限执行前缀，原生工具体的位置至多出现一次；接上公共入口的 ID 唯一性后，按任意实际进入次序排列的调用 ID 也不重复。[批次组合定理](BatchAdmission.lean)

固定版本的应用与包源码中，检查器逐文件核对 12 个直接命名的边界调用或构造点，覆盖两个提供者的注册、公共入口调用、管线构造、批次转交和顶层或嵌套分派。清单包含实验性 CUA 的公共调用以及私有程序工具工厂；测试支持包单列在扫描范围外。1020 项差分观察直接执行源码的注册与选择、两个执行器、批调度、嵌套 start 回调和共享策略管线。夹具提供作用域、审批答复和计数工具体。该清单限定于显式命名的源码位置；动态别名、外部插件和业务工具内部 I/O 仍需独立论证。门控定理从当次策略与守卫的结果起算，完整有效策略的产生和资源动作匹配仍待连接。[边界位置检查](executor-sites.cjs) · [离线对照](executor-entry-compare.cjs)

### DSH 的 write 从会话权限到目标文件发布（P1、P3）

默认 Web 的 standard、cordis 和 ptc 预设装载文件工具，minimal 显式关闭 write。以下定理从调用已进入原装 `write`、沙箱提供者已装载、参数验证成功起算。模型跟踪目标文件的发布尝试。临时文件准备、发布完成后的读回，以及外部进程的文件系统操作另有可见效果。

`FileWrite.workspace_publication` 证明，在工作区写模式下，每一次交给 link、rename 或 Windows 替换函数的目标，都是沙箱对本次 displayPath 重新解析得到的路径，发布的内容也等于工具本次收到的内容。每次都可指出一个允许根，其来源为工作区、验证过的额外目录、规范化后的 /tmp 或平台临时目录。路径按平台规则等于该根或有带分隔符的前缀，或者某个祖先的设备号和 inode 与根的观测值匹配。`path_allowed_iff` 对任意有限成功遍历给出双向刻画。`publication_bound` 还要求已有文件的类型、版本或创建条件通过。`widened_write_approved` 把改变本次有效模式的审批绑定到相同 agent、write 和 callId，保留会话与原目录配置。

源码抽取器校验工具、沙箱、本地写入器和发布函数之间的调用参数。LemmaScript 翻译模式与平台分支，Lean 描述有序根检查、祖先遍历、版本守卫和发布尝试。108 项差分运行固定 TypeScript 的工具体、扩权适配器、目录检查、本地写入器和原子发布函数，另有 40 项独立路径检查。操作系统文件读数与系统调用由内存夹具提供。模型容许缺失、错误和 Windows 替换回退。路径重新解析、大小写折叠和目录身份来自宿主观察，定理无法据此保证检查之后 OS 路径始终指向同一个文件对象。[Lean 定理](FileWrite.lean) · [源码对照](file-write-compare.cjs)

### DSH 的编辑、补丁、删除和移动（P1、P3、O3）

原版 Web 将文件工具装在预设作用域。standard、cordis、ptc 开放 `edit`，minimal 关闭。四个预设都关闭这套工具的 `apply_patch`。base 的 `fs-observation-policy` 也处于关闭状态。Web 的 `workspace-changes` 在 edit-intent 中等待下游返回和捕获完成，原样交还下游的版本守卫。若下游使用工具自带的默认回调，守卫为空。由此不能要求每次编辑都先有一次当前会话的读取记录。

`edit_call_authorized` 从已验证参数的原装编辑工具出发。在生效的预设中，本次 actor、原始路径、调用 ID 和沙箱设置经过工具自己的解析与扩权流程。任何对目标文件的发布都使用通过沙箱检查的目标；提供版本守卫时，该文件在锁内观测到的版本必须匹配。定理还给出在该目标上读到的文本经字面替换及换行恢复后交给发布函数的内容。`edited_iff` 刻画匹配次数和 replace_all。`edit_call_widening` 将单次扩权绑定到本次 edit 审批。

底层 patchText、deleteFile、moveFile 的定理从调用提供者起算。移动使用同一次显式策略，允许两次目录检查读取不同的文件系统状态。每次发布或删除尝试都要求两个端点已分别获准，重新解析后的键互异。目的写入返回且读回检查完成后才尝试删除源文件。若该删除报告文件系统错误，提供者返回带目的端结果和 sourceDeleted=false 的部分结果。目的端发布之后读回抛错也会阻止源端删除。调用失败可以伴随已发生的发布。定理描述传给系统调用的路径和提供者观察到的结果。OS 对路径的最终解析、外部并发写入、动态服务替换和补丁文本匹配器的普遍正确性仍在边界之外。

219 项文件操作差分对照覆盖工具预设、版本与类型检查、普通文件编辑及其换行处理、读写故障、平台替换分支、移动的部分结果和取消时刻。夹具运行固定版本的工具、沙箱、本地锁与写入/删除实现，在内存中记录系统调用。补丁匹配器在差分中运行原版，定理将其返回值作为输入。[Lean 定理](FileMutation.lean) · [源码对照](file-mutations-compare.cjs)

### DSH 编辑确认和 Web 文件订阅的证据（O1、O3、D2）

原装 edit 成功时，工具返回第一次解析所得的路径、锁内读取的原文和替换后的文本。面向模型的初始确认句使用这个路径和 replace_all 标记。沙箱提供者可能在写前重新解析同一 displayPath；交给发布函数的是检查过的键。两次解析所得的键相等时，正文所指路径与发布目的键相等。正文返回的 before 与 after 使用编辑器的文本表示，写入时还会恢复所观察到的换行格式。[编辑返回值和发布证据](FileReport.lean)

工具调用 fs/observed 时携带原执行对象、第一次解析的 target 和提供者给出的版本。版本取自发布后在实际目的键上发起的 stat。正常时按设备号、inode、大小、修改与状态变更纳秒时间拼接十进制值。Node 的 Error 带 ENOENT 或 ENOTDIR 时得到 missing 标记，标签仍为 present；其他读取错误终止返回。版本仅进入观察事件，结构化返回仍含路径、原文和新文。定理观察事件发出、工具体返回及该工具自身的渲染，后置插件、持久化日志和界面交付有各自的边界。

默认 Web 的 workspace-files.changes 在订阅 ready 后，按目标键筛选本订阅队列。匹配的通知触发一次新的 stat；推给订阅者的版本或 absent 来自此次读取。若当时是目录，还要通过工作区包含判断。对任意有限队列，固定匹配次数、读取结果及取消观察，更换通知载荷或插入无关目标的通知，均保持输出帧序列。不同调用可以指向同一个键，每次匹配都会触发读取，帧中没有触发调用的 ID。定理从已打开的订阅开始，不涵盖网关准入、原生 watcher 可靠性和持久留存。[文件订阅与编辑事件](FileWatch.lean)

差分检查运行原版的 mutationResult、格式化器、本地 stat 投影、环形队列和异步订阅迭代器。246 项检查对照编辑事件、结构化返回和确认句，168 段独立订阅轨迹覆盖排队、版本更新、缺失、错误及取消，另有 8 次将原版编辑与订阅服务直接连在一起的对照。宿主文件系统调用在内存中提供。[编辑对照](file-mutations-compare.cjs) · [订阅对照](file-watch-compare.cjs)

### DSH 文件订阅使用哪个会话和目录（P1、D3、O3）

对固定版本的 `workspaceFiles/changes` 签名，网关从已校验的 `workspaceFileScopeId` 提取 session 资源。若方法没有替换该种资源的 reader，其他默认资源声明不会改变这个 ID。流调用成功进入时，Peer 在准备阶段存活。调用者是 owner，或授权快照在实际检查位置允许该调用者订阅这个会话。准备好的参数依次为该 ID 解析出的作用域对象、请求中的路径、此次流调用的取消信号。签名取自固定包的 Typert Host 产物。部署前提为该描述符当前仍然挂载，原装 provider 仍然提供同一个标称类型，策略、文件系统与服务返回值按各自调用取样。[网关和参数定理](WatchScope.lean)

存活会话使用此次沙箱策略解析出的目录。仅当会话未加载才按同一个 ID 查持久化头部，头部存在后依次取投影缓存中的工作目录、头部 cwd、部署根目录。空字符串保留，取值抛错阻止产生作用域。wire lookup 调用持久化 stat 时没有传递流的取消信号。随后订阅才对流和 follower 的组合信号检查取消，并以所选目录为 cwd 解析请求路径。

发出第一帧 ready 说明在该次准备中成功解析了根和目标，读取了目标元数据或缺失状态，且目标 watcher 已安装，各检查点观察到的状态允许继续。若初始读数是目录，还必须通过该根的包含检查；普通文件和缺失条目遵循文件系统提供者的读取权限。该定理仅陈述首次 ready 时已有的证据。宿主注册和文件系统回调作为输入，操作系统的最终解析、后续通知是否送达以及跨会话的全局数据隔离仍需独立论证。[启动定理](WatchScope.lean)

异步会话查询、回退顺序和订阅准备在 Lean 中手工翻译。目录检查复用了从 TypeScript 提取后用 LemmaScript 翻译的 watchForbidden。固定 DSH 的 WorkspaceAnalyzer 在 Host tsconfig 下分析整个 workspace-files 包，再由 FaceModelEmitter 输出包的 Host JavaScript。测试加载生成的 TYPERT.invocations，读取 changes 的两项参数、字符串 codec、lookup 类型符号、流模式和取消槽，生成供 Lean 使用的定义。该步骤使用 TypeScript 6.0.3、Zod 4.6.6 和生成器自己的依赖。独立运行时，DSH_TYPERT_PROJECT 应指向能解析 TypeScript 与 @jridgewell/gen-mapping 0.3.13 的项目目录，DSH_ZOD_ROOT 可指向相应版本的 Zod。两次生成的整个 Host 包文件逐字节一致，大小为 56,272 字节。日常回归核对来自全 Host 生成的 SHA-256。要重新对照两条路径，在已提供锁定依赖的 DSH 源码树上运行下列命令。参数为 DSH 根目录与已有的输出目录。该命令执行所有 Host 贡献包的分析，并选择 workspace-files 产物。生成器沿用上游打包配置跳过独立的 TypeScript 项目诊断。[描述符生成与转换](workspace-watch-descriptor.cjs)

```sh
node experiments/security-catalog/workspace-watch-descriptor.cjs --verify-whole-host "$DSH_ROOT" "$OUTPUT_DIR"
```

对任意会话 ID 和路径字符串，Lean 检查生成描述符对这两个字段的验证结果。对有效挂载，若非 owner 在任何资源检查位置均无此会话的权限，请求在查找会话前即停止。成功进入且打开订阅时，获准的会话、实际参数对象、传入路径和信号、解析目标所用的工作目录相互对应。定理使用当前请求的权限快照，可容纳其他默认资源声明。[组合定理](WatchInvocation.lean)

120 组原版 lookup 与文件订阅场景分别对照资源、作用域和就绪结果，共 360 项。另有 52 组从原版网关和访问策略进入同一服务的场景，每组分别对照准入、进入业务方法和第一帧 ready。覆盖 owner、授权会话、授权仅覆盖其他会话、身份已结束、描述符已卸载、provider 类型不一致、参数错误及目录检查。服务表、文件系统和会话存储在内存中提供。[订阅对照](watch-scope-compare.cjs) · [网关至订阅对照](watch-invocation-compare.cjs)

### DSH 本地二进制文件预览（D2、O3）

`workspaceFiles/readBytes` 从已解析的会话作用域开始。服务先检查目标路径本身的类型，再对解析出的键读取类型、版本和可选大小；两次类型判断都要求普通文件。提供 baseFile 时，同样先检查这个基准文件，再以它的父目录解析相对路径。默认本地读权限允许读取工作区外可读的普通文件。模型将路径库的解析和文件系统的实际解析结果作为输入。[路径和返回值定理](BytePreview.lean)

默认范围上限为 2 MiB，完整文件上限为 32 MiB。完整读取先根据提供者自己的 stat 拒绝过大的文件，再请求从第 0 字节到上限（含）的流。多读的一个字节用于检测文件增长，任一数据块让累计大小超限就没有成功返回。范围读取按 Node 的闭区间 start/end 取数；在成功读取期间内容稳定且 Node 兑现区间语义时，返回字节正好等于从 offset 起最多 length 个字节。固定路径、公开元数据及窗口内容，仅改变窗口外的数据，两次成功响应的元数据与附件内容相同。定理允许 HTTP 表单的随机边界不同。

报告中的 version 和可选文件大小来自 API 的那次 stat。范围响应有 size 时用 offset 加实际返回字节数与该快照比较，没有 size 时用实际返回量与请求量比较。两次 stat 和打开流之间允许文件变化；证明只将版本关联到那次元数据观察。[字节和 EOF 定理](BytePreview.lean)

差分直接运行固定版本的服务方法、本地文件提供者、生成的严格结果编码器和 HTTP multipart 封装。使用临时文件和 Node 文件流，覆盖 75 次预览、72 项原始数值边界、68 项附件对照。附件场景在复制后修改底层数组，再读取响应，并检查 `data` 对应的附件和全部公开字段。范围限制、截断判断、流终点和 EOF 分支由 TypeScript AST 提取后经 LemmaScript 翻译。文件读取循环、服务调用顺序及联合证明在 Lean 中描述。模型从已获调用的文件服务开始，OS 和 Node 流、Blob 复制语义是外部契约。[源码提取](extract-byte-preview.cjs) · [源码对照](byte-preview-compare.cjs)

### DSH 网关访问拒绝的 HTTP 响应（P1、D2）

固定版普通 RPC 解码参数后，网关先计算访问策略，再查询接收者和业务参数。对每个请求，模型保留绑定列表及顺序、每次条件调用的结果，以及可选的策略解释。Lean 证明带拒绝原因的决定与原准入模型对放行与否完全一致；同一请求只要在这一步被拒绝，任何后续 provider、接收者及方法的选择都无法让它进入业务方法。[网关准入与拒绝原因](Refusal.lean)

策略在第一个未获准的资源处停止。如果规则扫描到末尾，采用该资源上第一个匹配条件给出的拒绝理由；后续匹配条件仍可批准，抛错则产生固定策略错误。没有条件理由时才使用策略解释或默认理由。HTTP 错误的 details.reason 会原样公开选中的理由。固定请求标识和动作时，两个拒绝响应的 JSON 值和有序序列化同时相同，当且仅当选中的理由相同。另有独立定理允许任意替换 bindings、condition 和 explain 所抛异常的消息，保持其余策略输入固定时，公开拒绝响应不变。这里假设 Host 的错误上报正常返回，并固定回调的其他可见效果。该结论覆盖可表示为 Lean String 的理由及 HTTP 错误正文；资源读取器可以在策略判断前运行。内部日志、计时、参数验证失败、进入业务方法后的异常不在这条定理内。[响应与回调异常证明](Refusal.lean)

门控和绑定扫描复用了 LemmaScript 翻译出的判断。HTTP 错误代码、消息模板、details 字段和默认理由取自固定版的 TypeScript AST，响应使用已有的 RPC 序列化模型。128 组内存调用运行原策略、网关和 HTTP 封装，分别对照策略理由与完整 JSON 响应文本。覆盖多个资源、重复资源、空理由、后续批准、异常、owner 和快照例外。[源码投影](extract-refusal.cjs) · [差分对照](refusal-compare.cjs)

### DSH 策略异常在 Host 中的可见性（D2、O3）

普通 RPC 到达权限判断后，绑定列表、匹配规则的条件和拒绝解释都可能抛出异常。模型追踪实际到达的回调、它接收的资源位置和它抛出的值。Lean 证明，到达错误上报的调用会以 `policy-failed` 被拒绝。反向推断有一个限制：策略也可以正常返回理由字符串 `policy-failed`；这两种情况下，调用方收到的拒绝正文可以完全相同。[异常来源与公开响应定理](PolicyWarnings.lean)

第一次上报某个策略注册对象的异常时，DSH 先把该对象加入集合，再向 Host 的 `logger.warn` 依次传入说明和原异常对象。此后该注册再次失败时，两次调用都被跳过。`invalidate(principal)` 在筛选订阅者前清空整个集合。定理对任意有限请求和失效历史给出哪些异常值会被交给 logger。它以两个 warn 正常返回、上报期间没有重入为前提，观察边界止于 logger 接收参数，日志如何格式化、存储及谁可读取取决于日志后端。[历史定理](PolicyWarnings.lean) · [源码投影](extract-policy-warnings.cjs)

默认部署的适用性另有源码检查。固定版 Web 配置选择 base 和 web-app，base 挂载 RemoteAccess。在仓库各包 src 目录中，具名的直接策略注册调用来自可选的 LiveShare，注册 share-viewer；该包未出现在这两个默认包的显式挂载中。扫描范围限于被 Git 跟踪的 JS、TS 源码和包声明的补丁，未建模反射式加载。在没有已注册策略时，Lean 证明上述回调不会生成告警。固定 RPC 标识和动作，非 owner 在准入处观察到的拒绝正文（或没有拒绝）相同，当且仅当两次资源解析同为有效或同为无效。这一位信息可见，资源 ID 与排列在这一观察面上不可区分。[部署检查](policy-profile.cjs)

190 项告警对照检查了 128 次 RPC、17 次真实注册/上报/失效操作及 14 次连续决策/失效操作。后两组在每个前缀比较告警顺序和去重集合；回调测试还比较 logger 收到的对象与抛出对象是否为同一个引用。[源码差分](policy-warning-compare.cjs)

### DSH 二进制预览的会话授权（P1、D2）

对固定版本默认本地部署的 `workspaceFiles/readBytes`，从 Typert 实际生成的描述符读取参数顺序、lookup 的 wire 字段和类型符号、取消信号参数，以及 options 的嵌套 Zod 结构。模型区分必传的 options 对象与可选的 range、baseFile，按原 codec 丢弃对象额外成员。数值输入从宿主已解析的 JSON Number 开始。[描述符提取](byte-access-descriptor.cjs) · [参数解码](ByteOptions.lean)

`denied_before_lookup` 证明非 owner 对请求会话缺少授权时无法通过准入。`attachment_origin` 对每个成功返回的模型请求，把授权中的会话 ID、lookup 得到的作用域、实际调用的位置参数、这次调用使用的文件系统及最终 multipart 附件连在一起。`authorized_attachment_cap` 进一步给出获准响应的范围或整文件大小上限。前提包括原版描述符和 provider 已安装、对象引用能取回原作用域，以及范围流遵守给定读取长度。会话选择与路径限制是两件事，默认本地部署允许读取工作区外的部分文件。[组合证明](ByteAccess.lean)

130 项对照涵盖 16 个原版 codec 输入和 38 次 RPC，每次分别比较网关准入、业务方法是否被调用和最终附件。对照运行原版网关、权限判断、lookup、文件服务、结果 codec 和 multipart 封装。会话存储和文件系统使用内存夹具，两个会话有不同的路径及字节内容。[源码对照](byte-access-compare.cjs)

### DSH 一批模型调用中的位置与审批（P1、P2、O3）

输入是一次 executeToolBatch 调用中有序的模型工具块。从第零个位置开始，批调度按原顺序准备一个前缀，每项的工具名、callId、参数及传入的 agent、toolSet、signal 来自该位置。空参数解析为空对象，非空参数取宿主 JSON.parse 的结果，解析抛错则保留原文。准备后的分派位置构成准备位置的有序子序列。接入 Cordis 续调定理后，每个输入位置最多进入一次原生工具体。该层允许重复 callId。公共模型批次到达这一层前已检查 ID 互异。[批次定理](BatchAdmission.lean) · [续调定理](Waterfall.lean)

中止时，调度器等待已经分派的任务并处理它们的结果，再给尚未启动的位置登记跳过。对正常或排空中止的返回，准备与成功登记的跳过合在一起正好覆盖整个有序输入；异常和等待中的有限轨迹只保证覆盖一个前缀。此处的跳过专指调度器的 settlement.skip 分支。仅凭结果中的取消错误码无法区分它与准备阶段返回的取消结果。此次证明不推断一次准备必然产生副作用，也未证明外部工具幂等或日志在崩溃后可恢复。

源码投影用 LemmaScript 处理启动条件、并行重判、立即结果分支及非空参数判断。Lean 手工描述外层游标、组内计数、进行中的分派和等待阶段，保留 prepare 已经开始但 nextToStart 尚未递增的间隙。模式读取、Promise.race 的获胜项、日志与提交回调结果以及取消读数构成环境输入。定理适用于有限历史；持续不返回的工具可以一直占用已分派位置。[提取器](extract-batch-admission.cjs)

差分直接运行固定版本的 executeToolBatch 和 runGroup，给内存工具分派可控的 Promise，逐个选择结算次序。176 个批次对照完整的位置与终止轨迹，覆盖重名同 ID、动态执行模式、准备期间另一分派失败、逆序结算、部分跳过和提交失败。另有 4 组输入规划检查和 9 项显式并行上限校验。另有两组直接送入内部调度器的三调用审批批次，三个输入使用同一公开 callId，分别比较位置与审批归属、模型参数和实际进入工具体的次序，共 8 项检查。[调度对照](batch-admission-compare.cjs) · [三调用审批对照](batch-approval-compare.cjs)

### DSH 工具结果怎样指回开始记录（O1）

调度器在每组的位置 i 保存开始事件的序号。工具可以逆序完成，但提交游标停在本组第一个尚未就绪的位置。提交时，调度器从同一位置取工具块、定稿值和开始序号。被中止而跳过的位置也会先写开始记录，再写合成结果。[固定源码抽取](extract-slot-references.cjs)

Lean 对任意有限操作历史做归纳，证明每条已写入的批次结果只有一个来源序号，该序号严格小于结果的位置，且指向该次调用的开始记录。证明用组实例和数组位置标记调用；这两个标记只存在于模型。实际回查只用同一会话和日志中的来源序号。证明允许其他批次和普通会话事件穿插，覆盖提交前中断留下的日志前缀。它把日志开关和每组输入视为固定值，用传入的函数表示定稿处理，持久化到磁盘及冷恢复由其他模型单独处理。[Lean 定理](SlotReferences.lean)

差分检查把固定版本的 executeToolBatch、runGroup、BatchSettlement、结果消息构造器和 Session 追加方法接起来。测试控制工具的完成时机，比较每个观测点的完整日志投影，包括开始参数、最终正文和来源序号。用例让两个批次复用同一工具名和 callId，穿插其他日志，并覆盖关闭日志、提前中止和追加前失败。源码提取和这些有限观测共同支持手工状态机与 TypeScript 的对应关系。[差分检查](slot-reference-compare.cjs)

### DSH 冷恢复怎样判定哪一项还要补记（O1、O3）

运行时按批次位置记录工具结果。冷恢复逐条读取保留下来的事件，使用以公开 callId 为键的 Map。助手消息再次声明同 ID 时覆盖回合和步骤，并清空旧的开始序号。此后同 ID 的开始事件留下最近一次开始序号。遇到追加的结果消息时，读取消息来源中的 callId，再核对回合和步骤，匹配后删除待补项。此判断不读取结果的 sourceEventSeqs。步骤结束及回合边界会清空待补表。[源码投影](extract-recovery-keys.cjs)

对任意有限历史，Lean 证明，独立追踪一个 ID 得到的状态，等于从完整待补表筛出该 ID 的全部条目。对成功计算修复后缀的未结束回合，又证明了后缀开头全部合成工具结果的内容及次序。筛出指定 ID 后，结果的数量以及 JSON 中的来源序号完全由该 ID 的状态决定：已清除时为零条；仍待补时为一条，有开始序号就引用该序号，否则缺少来源字段。多个调用复用同一公开 ID 时，这给出了恢复器可区分的粒度。定理以恢复器实际读到的日志为输入。[Lean 定理](RecoveryKeys.lean)

差分检查对每个日志前缀运行固定源码的 ToolCallRecovery 和 interruptedTurnClosers，分别比较每个 ID 的待补字段以及完整修复后缀，包括序号、错误正文、时间和结束记录。覆盖多个 ID、重复声明、重复开始、正常结果、无关事件以及步骤和回合边界。[差分检查](recovery-key-compare.cjs)

### DSH 网关用哪一份定义做权限检查（P1）

普通远程调用先按端点名选择描述符。它决定请求可以带哪些字段，以及后续检查哪个动作和哪些资源。Typert 在同一个注册表实例里记住每个成功注册过的严格端点。卸载后仍保留这项历史。只要曾经成功注册，后续查找都取当前严格定义；当前没有严格定义时直接停止。新的注册表实例从空历史开始。[源码抽取](extract-strict-registry.cjs)

Lean 对任意长度的注册与卸载序列证明上述规则，并把当前严格定义接入网关的参数验证和资源计算。批次里端点名或 invocation ID 冲突、单项定义无效都会使整批验证失败。旧注册的清理回调无法删除另一 owner 已经注册的替代项。模型把严格描述符作为完整参数保存，以对象身份标记 owner 和同一注册项；单项 schema 验证结果、是否进入注册 effect、首次通过反射解析出的定义是模型输入。证明约束每次重新选择描述符时的行为，已经选定描述符的在途调用不在这条撤销定理的范围内。[注册历史与网关定理](DescriptorRegistry.lean)

差分运行固定源码的 TypertRegistry.register、DescriptorStore、撤销回调、网关描述符选择和 prepareInvocation。每一段注册历史都核对多个端点的历史标记、实际选中对象，以及不同参数名是否能越过验证进入接收器查找。测试提供内存注册上下文、固定的反射结果和 owner Peer。[源码差分](descriptor-registry-compare.cjs)

### DSH 普通远程调用如何进入业务方法（P1）

一次普通调用先检查 Peer 存活，选择端点定义，验证原始参数，并用这份验证结果决定资源访问。通过后才解析接收器所在的 Context、检查服务的原始绑定、解析业务参数，再从携带本次 invocation 的服务视图读取实现方法。一元调用和流调用都通过 Reflect.apply 进入业务方法，并先检查载体和方法模式是否匹配。[源码投影](extract-gateway-apply.cjs)

Lean 把注册表选择、参数验证和现有资源授权定理接到这次方法调用。它证明进入所需的条件、实际方法和接收器的来源，以及每个实参的位置。Context 和 lookup 提供者必须满足描述符指定的 wire；严格模式还检查类型标识。服务绑定必须指向原始对象且匹配服务名与命名空间。Promise.all 保持参数声明顺序，只有声明取消参数的方法才在末尾收到本次信号。invocation 元数据保留原始请求，权限检查看验证后的值，lookup 参数传给业务方法的是提供者解析的结果。[Lean 定理](GatewayApply.lean)

证明把一次调用读到的描述符内容视为固定值，记录各阶段观察到的宿主结果。接收器初次读取时检查绑定，参数完成后从扩展 Context 读取业务视图。该视图的服务身份和方法实现依赖 Cordis 及服务提供者。提供者、编解码器的内部副作用，及业务方法进入后的行为另计。该性质描述每一次方法进入，准备过程等待中的调用可一直没有结果。

差分运行固定版本的 invoke、stream、prepareInvocation、上下文和参数解析、GatewayInvocation 以及实际的 Reflect.apply；业务方法只记录内存观测。用例对照原始 Peer 和参数对象、绑定的 this、实际方法成员、参数顺序和信号身份，包括逆序完成的 lookup、准备期间登记项换代、载体模式不匹配和业务方法进入后抛错。流迭代和输出编码不在此处的入口观测内。[源码差分](gateway-apply-compare.cjs)

### DSH 的 Peer 取消如何影响正在运行的调用（P1）

无上行的一元方法直接使用载体信号，缺省时使用固定的未取消信号。有上行的一元方法合并控制器与可选载体；流方法还加入自己的 Peer。不同来源可以指向同一信号对象。Lean 按实际身份计算参与集合，把选出的信号接到调用元数据以及末尾可选的取消参数。模型按合并顺序读取已经取消的来源，之后保留第一个生效的取消原因。[源码选择](extract-gateway-cancel.cjs) · [方法与信号定理](GatewayCancel.lean)

流生成器在每次调用底层 next 之前检查信号。此时已经取消，会直接进入清理。若取消发生在已发起的读取中，Promise.race 的胜者决定本项是否交付；即使当前值先胜出，下一次请求也不会再启动底层读取。清理先移除监听器，再等待上行关闭，成功后才尝试调用可选的 iterator.return。对相同的调用、迭代器结果、竞争胜者和清理条件，去掉不属于本调用的信号事件，投影得到的拉取、交付和清理轨迹相同。定理从生成器开始执行循环处起算，业务工具对信号的响应及其外部副作用由业务实现决定。

差分使用固定源码的 methodSignal、cancellableStream 和运行时原生的 AbortSignal.any。检查包含来源身份重合、构造前已经取消、重复通知、无关信号、读取期间两种竞争次序、迭代错误和上行清理失败。每次消费者请求完成后比较累计轨迹，因而也能观察到取消后是否又调用了底层 next。[源码差分](gateway-cancel-compare.cjs)

### 默认 Web 原始上传的授权与回执归属（P1、D3）

FileUploads 把 POST /api/session/uploadFileBinary 注册为 streaming 精确路由。接入已有默认 Host 凭据与精确路由定理后，进入附件保存方法要求本次验证选中的 Peer 具有 owner 角色。处理器要求 application/octet-stream 和非空 sessionId，按请求的标识先找在线 Agent，缺少时调用登记的恢复器；存储只接受普通 Agent。未提供 mediaType 时把数据流、请求信号、可选名称交给文件后端。提供 mediaType 时走图片分支，包括值为空字符串的情形。[源码提取](extract-raw-upload.cjs)

图片必须匹配允许的媒体类型。对于固定长度的字节块，图片保存入口拿到的字节按分块顺序连接，总长同时满足单图和整条消息上限。证明把 reader 的终止、各处取消检查及复制时观察到的字节当作输入。文件分支独立传递流，图片的这两个限额只用于图片。定理的存储边界为附件服务方法入口；保存效果以该服务的返回为准。[Lean 定理](RawUpload.lean)

签发回执时，服务要求保存已经成功，且按 Agent 公共 ID 再次查询仍得到原来的 Agent 对象。图片在保存后还要通过取消检查。回执按 Session 对象身份和回执串双重索引；对任意有限次登记，保留某个 Session 的登记就足以还原其上传回执视图。此处覆盖 stage 和 resolve，后续提示词绑定、消费与会话释放另有生命周期。冷恢复选出的 Agent 由登记的 resolver 提供，库函数的引用身份与附件服务的持久化均为外部输入。

差分运行原装 HTTP 分派器、上传路由、请求体 reader 以及 FileUploads 的保存、登记与查询方法。附件服务使用内存接收器。检查覆盖 owner 与成员、不同媒体类型、空图、两个大小边界、读取错误、保存前后取消、保存期间 Agent 被替换，以及同公开 ID 的两个 Session 对象使用相同回执串。[源码差分](raw-upload-compare.cjs)

### 默认 Web 提示词的附件回执绑定与撤销（D3）

对非空提示词，控制器先通过接收 Agent 的 Session 查每个文件回执，按原位置展开附件，再把内容交给附件服务。附件服务返回后，控制器检查重复请求、消息构造结果和当前 Agent 身份，随后按去重后的回执 ID 绑定本次请求。只有全部 ID 仍可查到，才进入 steer 或 followup。附件内容取自第一次查询，绑定对象取自第二次查询。两次之间用同一 ID 重新登记时，两者可以指向不同对象。入口已记录的重复请求可以直接返回 accepted，且这次调用的发送次数为零。[控制器与绑定定理](ReceiptBinding.lean)

绑定先保存每个对象原有的 requestId，再逐一写入。发送成功就提交。发送同步抛错时，守卫恢复捕获对象的旧值；若发送期间已撤销某个回执，回滚不会把它放回索引。Session 收到带字符串 rpcId 的用户来源 user/message 事件时，删除当前绑定到该请求的条目。释放 Session 会清除它的回执索引。对任意有限操作历史，只保留目标 Session 的操作即可还原其状态，即使另一 Session 复用了相同的公开 ID。[会话投影与回滚定理](ReceiptBinding.lean)

LemmaScript 翻译从固定源码 AST 取出的分支条件。提取器还核对绑定、回滚、更改索引与调用的若干关键语句和顺序。Lean 手写对象身份、可变索引、守卫快照和提示词控制流。模型将附件服务返回值、Agent 存活读数、重复请求读数及发送回调的效果作为输入；结论覆盖至发送调用和守卫结算。差分执行固定源码的回执登记、事件监听、解析、绑定守卫与提示词控制器，通过内存替身提供外部服务。328 项观察包含相同 ID 的两个 Session、绑定途中遇到缺失 ID、异步等待期间更换对象、发送期间撤销、重试以及失败后的回滚。[源码提取](extract-receipt-binding.cjs) · [差分检查](receipt-binding-compare.cjs)

### 默认 Web 提示词的重复受理凭证（O1、O3）

SessionCommandController 在每个 Session 对象上缓存三个值：已经读到的日志位置、见过的消息 ID、认得的请求 ID。新事件按顺序处理。只看 agent/inbox/spliced 的 inserted 部分和 user/message 的消息。一个消息 ID 第一次出现就占住位置，即使它来自继承历史、缺少 rpcId 或来源是工具。只有第一次出现的那条消息已越过继承前缀，来源为 user 或 retry 且带 rpcId，才登记相应请求。之后移除或重新插入该消息，都不会改变它第一次出现时的归属。[源码条件与遍历顺序](extract-prompt-history.cjs)

Lean 给出了请求命中的充要条件，还证明只追加的同一日志按任意批次分段查询，与一次冷扫描结果相同。把这些读数接入提示词控制器后，非空请求返回 accepted 而本次没有调用发送，必能在该 Session 的历史中找到满足首次出现条件的消息。这个结论覆盖入场、进入准入、附件服务返回后和异常处理四个检查点。它要求继承边界固定；“见过请求”的证据是内存会话日志中的事件，对模型是否执行、是否完成、是否已刷盘均无承诺。[历史索引与控制器组合定理](PromptHistory.lean)

差分使用固定源码的 hasPromptRequest、prompt、seq 和 snapshotEvents。内存夹具提供追加日志、外部附件服务及发送回调，按每次查询比较游标、消息集合、请求集合，同时比较实际受理结果与发送次数。覆盖继承历史、复用消息 ID、缺少 rpcId、单批多条、跨会话同名、不同读数时序和异常回查。[差分检查](prompt-history-compare.cjs)

### 默认 Web 提示词受理与 JSONL 检查点（O2、O3）

普通非空提示词通过内容准入后，followup 请求插入 next-turn，steer 请求插入 next-step。唤醒一个正在中止的活动会把后者改投 next-turn。新消息加到所选队列末尾，两个待处理队列中的所有消息 ID 必须互异。Session 提交 splice 事件并通知监听器，默认 JSONL 监听器把事件放进目标写句柄的缓冲区。插入与唤醒之间的顺序及目标选择取自固定源码，LemmaScript 翻译目标分支，Lean 建模两个队列的检查和这段同步操作。[源码投影](extract-prompt-checkpoint.cjs)

对于同一活跃会话的普通用户或重试请求，消息 ID 首次出现、处于继承边界之后且收件箱允许插入时，完成入箱就足以让下一次查询认出请求。在写入器尚未推进的调度中，这时仅用已确认行重建索引仍查不到新请求。对路由完整、顺序一致的同一 JSONL 写句柄，覆盖该前缀的检查点成功后，从全部已确认行冷扫描，与在已知会话前缀上增量扫描会得到相同索引。若一个请求在已确认行中新出现，能定位到包含该消息的成功批次，追溯 write 和 file-sync；首次物化还包括 link 和 session-dir-sync。与提示词控制器组合时，假定在各次重试查询之间没有其他生产者追加事件，本次同步发送的成败由收件箱插入结果决定。检查点之前和之后可以有其他发布。定理使用固定继承边界，磁盘结论截至 POSIX 调用返回，冷扫描的输入为已确认事件行。[受理、同步与重建定理](PromptCheckpoint.lean)

差分在已安装 JSONL 路由及活动驱动的条件下运行真实 prompt、send、收件箱操作、单事件 commit 和写句柄。固定生成的消息 ID，使用内存文件操作提供完成、挂起和失败的时序。逐次比较返回值、投递队列、插入位置、内存日志、写缓冲区及已确认行上的请求查询。覆盖重复提交、队列 ID 冲突、正常及中止活动、已有日志和首次物化，共 560 项观察。文件编码、操作系统实际持久性及重启解码依赖后端；这里直接在确认前缀上运行源码查询。[差分检查](prompt-checkpoint-compare.cjs)

### 从 JSONL 文件重开 Session 并识别已受理请求（O2、O3）

默认编码是 v4 Zstandard。读取器先验证独立的头帧，再把完整帧解出的字节送进 SessionLogScanner。完整帧组的末尾必须落在 scanner 已确认的行边界。若最后还有一个物理上不完整的帧，读取器尝试解出它已释放的字节，保留其中可恢复的完整行，报告这个帧的文件起点供重写。明文 JSONL 直接以最后已确认的换行定位截断处。Lean 证明了任意字节分块给出相同的行序列，以及未闭合行不会产生事件。扫描器遇到可恢复的坏行会记住中断位置，随后要么拒绝，要么保持此前的事件前缀和确认位置。[源码分支提取](extract-log-scan.cjs) · [行扫描和帧定理](LogScan.lean)

V4 行解码器从最后一个带 inherited 标志的 session/end-seed 事件取得继承边界。成功的 shared-frozen 恢复保留事件前缀，在相应分支追加普通 end-seed 标记。提示词索引忽略这个标记。组合定理 checkpoint_to_session 从已路由写句柄的成功检查点出发，结论是恢复后查询同一请求 ID 仍为真。它要求打开正确的当前格式文件、已确认行保留在完整帧中、原生解压给出相应字节、受检行解码为对应事件、继承边界一致，且最终校验与 Session 构造均成功。逐行 JSON 与 v4 编解码的对应关系是显式前提，按源代码调用的解压器、文件系统同步、断电行为及历史格式迁移仍在证明边界之外。[组合定理](LogScan.lean)

差分实际调用固定版本的编码器、默认 Zstandard 解压、v4 格式校验、readStoredLog、Session.fromRestore 和 hasPromptRequest。在临时目录写出并同步文件后，使用新的后端实例重开。默认编码下的完整文件和可恢复残帧还由新的 Node 进程独立打开并查询。282 项观察覆盖两种编码、父子会话、重复消息 ID、UTF-8 字符跨块、严格和可恢复扫描、完整帧及带完整行的残帧。文件布局测试使用正常进程读写和受控截断，断电或磁盘故障的物理效果由环境决定。[差分入口](log-scan-compare.cjs) · [固定版本源码加载](session-format-fixture.cjs)

### 默认 Web 账号凭据的接收方、登出重试与错误日志（D1、D2）

固定原装 Web 配置且启用内置账号 provider 时，六项操作读取同一类存储记录。模型中的认证发送要求记录类型为 grant、版本为 1、token 非空，且解析后的签发方等于默认平台 origin。资料、余额、登出以平台为接收方；通知列表、正文、事件以 harness 为接收方。每次请求只有一个账号认证头，并设置 Fetch 的重定向策略为 error。登出等待本地删除完成，仍可调度时使用刚捕获的账号发起撤销。任意重试序列最多发出六次请求，每次沿用同一 token。[Lean 定理](AccountRoute.lean)

固定公开输入、客户端元数据、调度及外部响应时，替换两个有效且请求头可接受的 token 保持请求的公开部分、其余请求头和协议错误日志的字段与值相同。服务端响应仍可决定错误状态、业务码和校验问题路径。校验使用固定源码 AST 和 LemmaScript 生成的路由、判断与常量，再在 Lean 中组合凭据选择、请求构造和重试。差分执行原 provider 和协议处理器，在存储、计时与 Fetch 边界替换外部效果，覆盖签发方不符、删除失败、取消、重试中更换存储凭据，以及响应大小边界等。结论止于客户端调用 Fetch 和该协议的诊断出口；URL 解析、DNS、代理与 TLS 仍依赖运行环境。[提取器](extract-account-route.cjs) · [差分对照](account-route-compare.cjs)

### Host 账号会话与设备身份（D2）

`getPlatformSession()` 的成功结果包含平台 origin、当前 grant 的 token、可选用户 ID 及部署请求头。默认配置的请求头为空，embeddedPageDist 字段省略。模型按源码顺序区分存储读取拒绝、无记录、校验错误、签发方错误、读取期间取消以及返回给 Host 前取消。每个成功快照使用的 token 都能接回同一条通过账号凭据校验的记录。这两个 Host 方法在固定源码上都没有 Remote 装饰器；调用者与间接转发仍需沿各入口检查。[提取器](extract-account-identity.cjs) · [授权来源定理](AccountIdentity.lean)

`getDeviceIdentity()` 并行读取设备和账号会话。成功对象只有 OS 版本、可选的有效设备 UUID 和可选用户 ID。对任意长度的资料缓存历史，公开用户 ID 必须来自使用当前 token 的一次 ready 资料写入；从那次写入到取值期间，缓存没有清空，也没有被另一份 ready 资料覆盖。保持空值有效性并一致地重命名存储与缓存中的 token，完整设备身份结果保持相同。仅替换存储 token 时，缓存匹配可能改变，用户 ID 也可能随之消失。Web bundle 中产品分析组件和 Desktop 遥测导出器的禁用条件均直接取自配置，两条条件在 `web` profile 下均成立。后者只说明这两个配置项，对其他日志或外部输出应分别检查。[缓存与设备身份定理](AccountIdentity.lean)

差分执行原 Host 读取、缓存写入、失效和设备身份方法，使用原凭据键构造器与 Zod schema，校验返回对象的全部字段、错误类别、读取键和缓存历史。并发读取均失败时由实际 Promise 的首个拒绝决定错误；模型标记错误来源，底层异常消息仍由存储实现决定。URL、UUID、OS 读取和 Promise 调度是模型的运行时输入。遥测对照解析固定的 Web bundle 并执行两个原始禁用表达式。[差分入口](account-identity-compare.cjs)

### 账号 RPC 与状态订阅（P1、D2）

固定账号包有 12 个远程端点。Typert 导出的端点和源码模式下实际装饰器登记的端点逐项对照，包括方法别名、调用模式、业务参数个数以及取消参数。对来自这张表的注册和回退，`account/watch` 只会调到 `watchState`，它的唯一实参是网关提供的 signal。定理覆盖任意长度的安装、卸载历史，包括同批次中无关端点和未成功的注册。私有 Host 会话快照、设备身份、推理用的请求凭据这三个方法均不在该账号表中。直接具名调用中，账号服务的设备身份读取会使用 Host 快照，Desktop Host 的订阅会在父进程仍连接时通过 IPC 发布快照。tool-cordis 的 API 目录另有该方法的签名文本。动态插件权限及 Desktop 的后续转发需要独立分析。[网关与状态定理](AccountWatch.lean) · [Desktop 订阅源码](../../upstream/apps/desktop-host/src/platform-session.ts) · [Desktop 父进程发布入口](../../upstream/apps/desktop-host/src/index.ts)

远程状态读取返回存储状态、当前登录尝试及平台的 usage 和 top_up 链接。credential-stored 表示记录通过存储格式校验；单凭这条状态无法推出签发方匹配或服务器接受了 token。没有记录时，状态会隐去已成功的尝试。暂时公开的 authorizeUrl 来自登录进度；更新未带该字段时它会从下一份视图中移除。状态订阅忽略纯身份通知，合并同批通知时保留 credentials-changed。读取期间若凭据生命周期已更换、用户取消或账号服务关闭，成功读到的旧视图会被丢弃。读取本身失败时错误先行结束流。固定公开登录视图（含服务器提供的浏览器 URL）、事件及调度，只要每次存储读取的分类相同，替换凭据保持整个有限观察序列、读取次数及错误类别相同。原始存储异常的文本、URL 查询内容以及其他包间接调用 Host 服务不在这条定理的观察范围内。[账号状态源码](../../upstream/packages/account/deepseek-account/src/index.ts) · [差分对照](account-watch-compare.cjs)

对照执行了 Typert 原分析器的装饰器与类型符号识别、调用模型构造、原 emitter 的远程方法表生成及运行时描述符装配，再将结果交给注册表和网关。差分使用真实账号类的方法和标准装饰器，同时比较源码模式、严格描述符注册成功和卸载后的行为。用于描述符路由的实验提供占位的载荷 codec、空 lookup 表和包准入结果；载荷编码、完整工作区编译及所有其他服务的注册行为不由该实验验证。订阅对照在存储 readRecord 处控制暂停和恢复，直接执行真实 getState、watchState、观察循环及登录进度更新。[Typert 对照适配](account-typert-fixture.cjs) · [AST 提取](extract-account-watch.cjs)

### DSH 的账号订阅如何到达浏览器

`account/watch` 的服务端迭代器产出状态后，网关把该值放入带 streamId 的 item 帧，按 JavaScript 属性插入顺序序列化，再通过该连接的发送队列写入 WebSocket。浏览器解析帧，按连接和 streamId 找到迭代器，并在交付前检查挂载和取消状态。提取器按 TypeScript AST 逐项翻译对象字面量，保留字段顺序、嵌套对象、字符串常量和每个字段取值的表达式。Lean 直接使用生成的构造函数，并分别核对状态、更新、正常帧和错误帧的公开结构。连续两次进入 waiting-browser 时，源码先删除旧 authorizeUrl 再加回。即使两次公开的字段名称相同，第二次的字段顺序也可能改变。[源码投影](extract-account-wire.cjs) · [Lean 模型](AccountWire.lean)

`written_token_bytes` 比较两次执行。每次读到的 token 可不同，但对应 token 的空值判断相同；公开登录进度、字段顺序、流 ID、错误载荷和物理写入调度相同。此时任意有限调度下传给 WebSocket 的 UTF-8 应用消息字节逐条相同，包括队列积压和闭合套接字丢弃的情况。`socket_read_origin` 将该流的实际写入关联回一次成功且仍有效的账号读取；结束和失败帧均不能产出状态值。普通存储异常的 message 会原样对外返回，结构化远程异常还携带 code 和 details，结论要求这些外部输入固定。

差分检查连接固定源码中的账号类、网关调用准备、流泵、客户端解析器和 Remote 句柄。时钟与进度由测试驱动，使用已登记描述符的 owner、宿主提供的服务视图、可控凭据存储和内存 WebSocket。逐项比较服务端写出的原始 JSON 文本和浏览器读出的值，包括控制字符、Unicode、数字到期时间、存储异常、取消与卸载。模型中的字符串取 Unicode 标量，数字使用运行时 JSON 数字拼写；JavaScript 孤立代理码元、运行时数值转十进制的实现、物理网络及 TLS 仍属于建模边界。[差分程序](account-wire-compare.cjs)

### DSH 的账号状态查询如何生成普通 HTTP 响应

`account/getState` 是一元 RPC。严格描述符的结果编码器由 Typert 按返回类型决定。检查器使用 DSH 锁定的 TypeScript 6.0.3，解析真实 AccountView 及 Branded 字符串声明，并执行 Typert 的类型检查、结果图转换及二进制编码器选择。固定版本得到 28 个节点。Lean 对该图求值，确认没有二进制叶子；实际生成的严格描述符同时缺省 encode 和 decode。对这个方法，Typert 的 schema emitter 也生成了真实的 Zod 结果工厂，差分检查用它校验查询结果。查询交付路径在没有 decode 时直接返回 result.value。源码反射得到的 src-json 描述符走网关的运行时对象遍历。对账号类构造的公开普通对象，遍历保留字段及顺序，附件列表为空。两条路径均由 Connection 的 JSON 响应分支交付。[Typert 图提取](account-state-codec.cjs) · [源码表达式与图的 Lean 投影](extract-account-unary.cjs)

`whole_observation` 同时比较 HTTP 正文字节、浏览器收到的状态，以及从服务器恢复的错误字段。保持公开登录进度、请求 ID、取消与挂载状态、存储错误载荷相同，两次存储读取只要具有相同分类，就得到相同观测；两次还可以分别使用严格描述符和源码反射描述符。成功值要求对得上发出的 rpcId，调用仍存活且挂载仍有效。普通存储异常的 message 会转发，结构化异常还会公开 code 和对象形式的 details。取消或错配在客户端产生本地失败，该定理对这些情况下是否还能读到服务器状态或错误作出判断。[一元查询定理](AccountUnary.lean)

差分连接原版浏览器 API、Connection 的 HTTP 请求和响应解析、服务端 Fetch 处理器、网关调用及账号读取。严格和反射两种路径都执行，并逐项比较响应文本、成功值和错误字段。凭据存储、owner 的服务上下文和 Fetch 传输在进程内提供。类型检查使用含账号包及相关类型声明的 TypeScript Program。字符串和数字沿用账号订阅模型的表示。默认从 DSH 的 typert/generator 包解析 TypeScript。独立安装 6.0.3 时，将 DSH_TYPERT_PROJECT 设为能通过 node_modules 解析该版本的项目目录。[差分程序](account-unary-compare.cjs)

### DSH 会话缓存与工具沙箱权限（P3）

`/permission` 和 `permissionPresets/set` 都能把预设中的模式写入会话日志。工具准备调用时，`sandboxPolicy.resolve` 通过会话对象取投影。缓存首次读取时重放日志，再次读取时只补读缺少的行。Lean 证明，对从零连续的日志和对应同一前缀的缓存，两种读取都得到依次处理整段日志的结果。延迟通知可以补齐中间的行，重复通知保留已有状态。补读遇到缺号会报错，已经处理的连续前缀仍在缓存中。[缓存定理](PolicyCache.lean) · [源码提取](extract-policy-cache.cjs)

`tool_after_command` 从 Web 命令实际提交的第 i 条变更出发。给定工具读到同一条记录、之后没有新模式记录，工具交出的沙箱模式等于这次获准所选的预设，或有绑定本次调用的更宽模式审批。审批策略和沙箱模式可以在不同时间读取。远程 RPC 也证明了已提交值的会话 ID、授权及预设来源。检查点恢复另有前提：存入的状态必须等于该会话对应日志前缀的计算结果。版本、序号和 schema 校验本身不能推出这个前提。对照使用固定源码中的注册表方法、会话读取方法、模式写入器和策略解析器；日志追加及宿主注册生命周期由测试夹具提供。[原版方法夹具](policy-cache-fixture.cjs) · [对照入口](policy-cache-compare.cjs)

### DSH 怎样写入和重新使用权限检查点（P3、O2）

默认 base 启用 `session-projection-cache`。它先取得同一 Session 的投影快照，再检查会话 ID 当前登记的对象。如果对象仍是原实例，它会等待 `sessions.flush(session)` 返回，然后才把快照写入缓存表。已经退役或已由同名新对象替代的实例跳过该等待。即使刷新期间出现新模式记录，此次缓存保存的仍是刷新前的状态。[源码提取](extract-policy-persistence.cjs)

`attached_disk_reopen` 给出了缓存快照和会话日志的对应关系。若此会话的 JSONL 写句柄按序收到全部记录并参与本次刷新，且缓存写入成功，则该写句柄确认的记录包含快照前缀，以及刷新期间接收的后续记录；用保存的行和这个已确认的日志重开，得到的模式等于重放整个日志。DSH 也允许在没有持久化监听器时正常结束 flush，此时仅凭返回不能推出写盘。[写入、日志确认和恢复证明](PolicyPersistence.lean)

准备新 Session 时，缓存按会话 ID 查表，再比较格式版本、创建时间、工作目录、是否来自种子及继承长度。没有匹配项时从完整日志恢复。若命中行在恢复时抛错，`hydratePrepared` 也会用完整日志重试。对从同一日志前缀产生的行，`refresh_history` 允许任意有限次冷读、追加和缓存回写失败，并证明最后一次读取仍等于重放。缓存表能否读回已提交的记录、系统能否保留已同步的文件字节、相同身份字段能否唯一标识该次生命周期，仍是应用层证明的前提。差分执行使用原版缓存方法、投影注册表和 JSON 快照函数，用可控的内存表和刷新结果覆盖失败、同名替换及逆序回写。[差分对照](policy-persistence-compare.cjs)

### DSH 本地子 agent 从委托到登记（P3、P4）

`startLocalNamed` 在第一次等待工作目录前读取父 Session 的显式沙箱覆盖，随后才调用 provider 的 `prepareContinuable`。内置 spawn 提供空种子，fork 再读一次父日志，只复制到最近一个 `turn/end`（含）为止。子 Session 公告以后，setup 写入描述符及委托行。父模式有显式值时，子工具继承取样时的值；父模式缺省时，子会话已有的值可以保留。对只有 fork 种子且没有本地模式修改的情况，若取样时没有覆盖而子会话最终有了覆盖，证明给出两次取样之间写入且落在已完成回合前缀中的父模式记录。这两个取样时刻不能合并。[启动控制流与 provider 投影](extract-child-start.cjs) · [定理](ChildStart.lean)

对新建的本地子会话，工厂等待 setup 完成并检查取消后才登记 Agent。中途抛错可以留下一部分已经写入的会话行；取消获胜以后，尚未结束的 setup 回调也可能继续运行。两种情况下都不能由这次失败的 setup 进入随后那次 Agent 登记。冷恢复直接读取子会话已有日志，跳过新建路径的委托写入。随后 Agent 登记表通过 agent/created 调用权限预设服务。若这次公告成功，已写入的 never 审批设置会保留。已有沙箱模式时公告保留它；缺少时补入 shell 默认模式。对于 auto 身份，定理要求自动模式的准入检查通过。该公告纳入了对子工具的模式上界证明。证明以成功返回的源码调用为观察点，独立挂载的插件和系统调用内部效果另计。

`web_edit_through_announcement` 从 Web 权限命令实际提交的第 i 条编辑，经父模式读取、子 Agent 登记及创建时的权限初始化，一直追到子工具。若此编辑在采样时仍是父会话最后的模式写入、默认审批服务在场、子会话的模式及 `never` 设置分别保持到工具的两次策略读取，则交给适配器的模式等于该次获准的父模式。任意有限层委托也保留显式父模式，只要中间没有新的模式写入。对照运行固定版本的启动管理器、Agent 工厂的发布回调、同一 Session 上的投影与文件工具策略解析。宿主登记、存储、目录设置等用可控测试对象提供。[原版源码对照](child-start-compare.cjs)

### DSH 子 agent 的工具预设（P4）

默认 Web 的宿主补丁禁用了宿主级的两条委托工具注册。随包的 standard、ptc 和 cordis 预设各声明 spawn 和 fork 工具，minimal 没有声明这两项。六条声明都没有另设子预设或开放预设名单。走这些工具时，模型省略预设才能进入继承路径。显式指定预设会被选择器拒绝。服务在启动时核对父 Agent 实例，并在延迟准备时核对 provider 实例。[源码提取](extract-delegation-preset.cjs)

父上下文关联的是某一版预设。同名预设重新登记后，成功加入父上下文的子 agent 仍按父上下文的版本查找工具。对于已取得引用的持有者，引用计数模型证明了持有期间旧版本仍在登记表中。独立选取预设时，若异步诊断期间同名定义发生替换，选择流程必须重新读取定义。对成功的直接工具查询，定理区分子作用域自身的注册，以及通过过滤器的继承注册。子作用域自身注册的授权来源、插件的外部行为及操作系统执行仍需单独验证。[Lean 定理](DelegationPreset.lean) · [原版选择器与预设登记表对照](delegation-preset-compare.cjs)

### DSH 子工具实际使用了哪一次注册（P4）

`stock_acquired_registration` 从一次成功的默认委托查到实际取得该工具的步骤。给定查询时父预设版本对应的作用域链、过滤器和注册历史，每个可用工具都对应历史中一次具体的注册。定理给出注册动作的位置、工具名、定义对象和注册上下文。该上下文属于子 agent、全局或这条链上的一层；步骤仍然开放，由同一个子 agent 读取，且这次注册在步骤开始时通过了启用判断。[组合定理](ScopedRegistration.lean)

注册序号区分两次使用完全相同定义对象的注册。对任意有限次成功或失败的注册尝试及撤销，已撤销的序号在后续历史中不能再次出现。即使查询后来回落到另一层的同名工具，原步骤也不能凭已撤销的注册执行。无步骤的直接查询另有定理：子作用域自身的注册优先；继承的注册必须经过所有相关过滤器；带启用条件的定义需要通过步骤查询。这里把工具注册成功所需的输出声明、超时与保留名判断从源码提取。JSON Schema 验证器的返回、属性读取成功、宿主上下文的标签和登记时的 fiber 状态作为观察输入。作用域层的更新按实际插入或撤销排序；异步卸载的中间状态由已经送达的撤销组成。[源码投影](extract-scoped-registration.cjs)

差分检查通过 Cordis 的调用方代理调用同一个工具服务，使用 DSH 的 createScope 创建带标签的上下文，运行固定源码的工具注册、预设挂载与继承、步骤查询、作用域存储和 Cordis effect 的建立与撤销。覆盖同名替换、同作用域不同上下文、条件工具、被拒的注册、过期撤销、同一定义重用，以及父 agent 改挂同名预设后子 agent 仍使用旧版本。定理追溯到调用注册接口的宿主上下文；插件如何获得该上下文，以及执行器最后向操作系统请求了什么权限，仍需另外证明。[源码对照](scoped-registration-compare.cjs)

### DSH 子工具的继承链从哪里来（P4）

子工具查找经过哪些作用域，由宿主保存的父指针决定。`source_edge_authority` 从空父表和任意有限次绑定、重绑尝试出发，证明最终存在的每条父指针都能追溯到一次成功写入。初次绑定要求这个子作用域还没有父指针。更换父指针需要早先为同一个子作用域创建的绑定句柄。两种写入都检查拟用父节点的完整祖先链，链中已包含该子节点时拒绝写入。相同目标的重复操作可以不改变最终父表。该定理刻画持有句柄能改动哪个节点。业务入口在什么条件下把这次改动授权给操作者，还需沿调用方验证。[父指针与句柄定理](ScopeLineage.lean)

`composeChild` 从父 Agent 的作用域读出它实际持有的预设版本，检查版本仍在表中，再执行子作用域的绑定。`valid_join_is_represented` 证明遍历深度足以覆盖有限祖先链时，每次满足源码条件的加入都能在模型中成功。`joined_executor_sources` 给出父、子各自查找执行器的顺序。先看 Agent 自身的注册，再看双方共享的版本链和部署默认值。一个已卸载的自身注册会使选择不可用。`moving_parent_preserves_child_executor` 证明单独移动父 Agent 的绑定、保持执行器注册不变时，原子任务的选择不变。`inherited_body_uses_parent_provider` 将默认委托和工具执行入口接到一起。父、子均无自身执行器注册时，子任务使用父任务在同一时刻可选的执行器，该槽位自己的策略仍须放行。差分通过固定源码的 composeFrom、bind、setExecutor 和 execute 使用同一套作用域对象与父指针，覆盖同名版本、重绑、局部覆盖、卸载及失效的释放回调。[定理](ScopeLineage.lean) · [差分程序](delegated-executor-compare.cjs)

`acquired_from_scope_history` 将父表接回已获步骤许可的子工具查询。从该次查询仍连着的预设版本向上遍历，只保留存在工具层的节点。对于一次成功委托和它读取的已启用工具，最终使用的注册只能来自全局、这个子作用域、或此次遍历确实访问过的祖先。整个链一定终止且没有重复节点。对照试验使用带步数的可执行遍历，每段历史同时检查深度证书；Lean 证明证书通过时与完整遍历相同。定理对任意有限历史成立。[提取器](extract-scope-lineage.cjs) · [父表写入、工具过滤与查询的源码对照](scope-lineage-compare.cjs)

### 默认 Web 中谁能切换会话预设（P4）

界面提交会话 ID 和预设名。对固定版本的普通 Web RPC，`seat_gateway_parent` 证明，每次实际改变预设作用域的父指针，网关在准备调用时都持有活跃 Peer。owner 可以进入；普通操作者要获得对这个会话执行 `agentPresets/select` 的授权。被改动的作用域属于本次请求按该 ID 解析出的 Agent，绑定句柄也来自这个作用域。定理同时覆盖反射描述符和严格描述符的字符串参数。[定理与前提](PresetSwitch.lean)

注册表按会话 ID 排队。轮到请求时，注册表检查此前捕获的 Agent 对象对应的会话，要求没有开放回合且最后回合号为零。检查与最后改写父指针之间有异步操作；定理只约束检查时刻。通知、会话日志追加发生在绑定之后。日志追加失败时，已发生的绑定仍可能生效。[并发与结果模型](PresetSwitch.lean)

差分验证在固定源码上采集 436 项观察，覆盖界面发起请求、两种描述符、会话 ID 复用、同名预设换代、前一请求失败后队列继续，以及绑定后的日志追加失败。对照实际执行所选注册表、网关和作用域代码，存储、诊断与传输环境使用内存替身。这一证明覆盖默认 Web 切换入口。[源码对照](preset-switch-compare.cjs) · [描述符生成](preset-switch-descriptor.cjs)

### 原装 Web 的事件转发与本地凭据通知（P1、D2）

固定版本的 TypeScript 转发表有 31 项。提取器把整张表及其资源读取规则转成 Lean 数据，其中 24 项按全局资源转发，5 项按会话转发，另有 2 项使用 waterfall 请求通道。网关逐个访问订阅者。普通非 owner 要有本次事件对相应资源的授权；订阅时取得回答权限的连接另有直接接收路径。每次访问都可以观察到不同的策略。对从空队列开始、始终没有策略的普通成员，任意有限调度下，此通知路径都不会向其 socket 写入事件。其他生产者仍可写同一 socket。[事件表提取](extract-stock-events.cjs) · [逐订阅者授权与写入来源定理](StockEvents.lean)

本地凭据文件成功重新加载时，DSH 先通知变化的引用，再通知变化的记录。每个通知只携带一个名字。能持续接收全部通知的人，可以从包中恢复哪些名字发生变化以及先后顺序。比较两次执行，若键的顺序、逐键变化判断和订阅者每次的权限与队列状态相同，更换凭据值不改变收到的通知序列。通用定理允许传入记录比较器。固定版本的具体比较器及其与通知的关系见下文。[凭据通知定理](StockEvents.lean)

89 组差分检查逐组比较 8 个订阅者的队列，涵盖固定转发表、资源参数读取、授权在广播途中变化，以及两套凭据值各自经历的 5 次磁盘快照读取。对照运行固定源码中的转发、权限检查、凭据解析及记录比较，磁盘读取和客户端使用测试替身。[源码差分](stock-event-compare.cjs)


### 凭据值何时被判为变化（D2）

提取器读取固定源码的 `sameJsonValue`，把各个提前返回分支和最后的逐键比较翻译成 Lean。左侧输入是成功解析的有限值树，保留对象身份和自有可枚举键；右侧按 JavaScript 的属性查询读取，区分不存在与存在但值为 undefined 的属性。字符串按 UTF-16 码元建模，有限数使用将正负零统一后的 binary64 位表示。`compare_correct` 给出精确的接受条件。对两个不同对象，要有相同的数组标记和相同的自有键数，且左边每个自有键在右边都能查到递归匹配的值。[控制流提取](extract-record-equality.cjs) · [比较与通知定理](RecordEquality.lean)

对一直有完整接收权限、队列一直打开的订阅者，两次重载收到相同通知序列，当且仅当发生变化的引用名、记录名及顺序都相同。对于普通订阅者，如果逐次的接收条件固定，把引用值和记录中的字符串各自做一一替换，通知序列也保持相同。应用到有效凭据时，替换须保留记录标签及相应格式。证明直接使用已翻译的比较器。JS 对象身份、属性读取和已解析快照仍是输入；从任意 YAML 字节到这些输入的对应关系有源码差分覆盖，尚无解析器语义证明。[完整观察条件与秘密替换](RecordEquality.lean)

35 个输入两两比较，共 1,225 对，包括嵌套记录、重复对象身份、对象键顺序、数组顺序、UTF-16 字符串和有限数。原有 89 组订阅者队列对照也使用相同的 Lean 比较器，其中 10 组直接读取本地凭据实现解析出的新旧记录。[比较器源码差分](record-equality-compare.cjs) · [通知源码差分](stock-event-compare.cjs)

### 凭据监视器拒绝重载时会保留什么（D1、D2）

原装本地提供者先检查文件，再读取内容。POSIX 上，即使仅设置了 group 或 other 的执行位，模式检查也会拒绝；Windows 走源码的另一分支。权限检查失败时，调用序列止于检查，文件读取与解析均未发生。这个结论描述 stat 所观察的模式，stat 与随后的 readFile 是两次系统调用。文件不存在时，提供者检查路径；若检查通过、后续读取也返回 ENOENT，且先前缓存了文件内容，仍然开放的提供者会发布空存储，通知删除的名字。[模式检查与重载决策](CredentialRefresh.lean)

对持续运行的监视器，权限、读取和解析失败都保留上一次的原文缓存、引用表和记录表，且这次不发更新通知。只要各次重载串行，任意有限历史之后的缓存，恰好是最近一次实际安装的快照；从未安装时就是初始快照。安装成功时，记录通知使用前一份与新安装的记录逐项比较。[历史与记录通知定理](CredentialRefresh.lean)

对 YAML 库返回语法错误列表的分支，DSH 新建的错误消息只使用文件名、按序出现的错误码和每个错误的第一个行列位置。固定这些字段和旧缓存，即便不同的文件内容在解析器原始错误消息中留下不同文本，监视器也会产生相同的缓存、空通知和相同的警告标题、文件名及错误名称/消息。重载时其他异常按原错误对象交给 logger，例如布局版本不受支持时，DSH 自己构造的错误可以包含该版本值。定理的观察范围止于 logger 调用的这些字段；错误栈、日志后端和通用 YAML 解析器未在这里形式化。模型假设发布和日志回调正常返回。[语法诊断与非干扰](CredentialRefresh.lean)

比较程序实际执行固定版本的权限检查、监视器、YAML 2.9.0 解析器、存储差异计算和警告处理，替代文件系统、日志后端和通知接收者。覆盖改动、相同内容、删除、关闭、语法和结构错误、读取失败和恢复；还逐一比较两种平台分支下全部 512 种低九位权限组合的决定与错误文本。两个控制流条件经 LemmaScript 翻译；消息模板从 TypeScript AST 提取，异步控制流与缓存更新在 Lean 中翻译。[源码提取](extract-credential-refresh.cjs) · [源码差分](credential-refresh-compare.cjs)

### 启动环境如何决定凭据来源和服务地址（D1、D2）

默认 CLI 的 profile 启动入口调用 `loadLayeredEnv`，随后把快照提供给宿主。启动器采集继承环境，校验两个文件的已解析条目，再把已有环境中缺少的名字补进去。任一文件触发策略拒绝时，两边都没有条目写入环境；原环境中的空串也会占住名字。启动快照保留各层自己的内容和来源。调用 `getFrom` 时，只搜索允许的层，并按源码固定顺序选择；Windows 使用 JavaScript 大写映射查找环境变量名，受管凭据表在两种平台上都按原名查找。[启动入口](../../upstream/apps/cli/src/bin.ts) · [宿主绑定](../../upstream/apps/cli/src/profile-boot.ts) · [启动与查找定理](LaunchCredentials.lean)

对两个都能成功启动的默认 Web 实例，固定继承环境、Harness 主目录的文件、显式搜索配置和 URL 验证结果。只改变与主目录不同的项目目录中的 `.env`，无法改变搜索的 baseURL 或未挂接连接的账号服务选用的 baseURL，也无法让后一项从可用变为不可用。指定受保护的目的地变量可能使整次启动被拒绝。当启动目录本身就是 Harness 主目录时，启动器对同一个文件采用主目录准入规则，快照中其来源标签仍写作 `project-env`。证明到两个消费者的地址选择为止；文件读取、Node 的 dotenv 解析、Windows 名称折叠和 URL 解析用宿主原语的观察值表示。[目的地定理](LaunchCredentials.lean)

对任一凭据引用，`resolved_origin` 证明每次成功读取都有可追溯的同名条目及相同的原值。受管文件优先；其次为非空进程值；再取项目与用户文件中优先级最高的已定义条目，并要求其值非空。因此项目层显式设置空串会遮住非空的用户层。对只有环境来源的凭据，保持选中的来源不变，改变秘密内容不会改变整个 `describe` 结果。受管文件返回的脱敏预览使用原有预览定理。[凭据读取与公开描述](LaunchCredentials.lean)

266 组对照实际运行固定源码的 CLI 加载、Node 的 `parseEnv`、快照查找、凭据 `resolve/describe` 以及搜索和账号服务的地址选择。检查覆盖源表中的全部受保护名字和前缀、拒绝后的环境、三层空值或缺失组合、相同目录、修改输入后的快照、重复层和名字大小写。测试替身承接文件读取、进程环境和宿主上下文；Windows 分支在模拟大小写行为的环境对象上运行。三项布尔判断由 LemmaScript 生成，名称表和来源次序直接来自 TypeScript AST，循环、Map 复制与各分支在 Lean 中翻译。[源码提取](extract-launch-credentials.cjs) · [差分检查](launch-credentials-compare.cjs)

### 从原始密钥到搜索请求头（D1、D2）

对于原装 Web 搜索的具名 API key 路径，`search_dispatch` 从一次发给 Fetch 的请求反推到本次配置指定的凭据引用和提供原值的条目。去掉原值两端的 ECMAScript 空白后，必须还剩至少一个字符，且每个字符都在 ASCII 33 至 126 之间。`x-api-key` 收到该值，`authorization` 收到同一个值加上 `Bearer ` 前缀。目标与本次搜索配置同源，无 URL 用户名和密码，方法为 POST，重定向策略为 error。此定理的前提是路由未选择账号，且没有配置字面密钥覆盖。[端到端定理](KeyAuthorization.lean) · [搜索发送点](../../upstream/packages/web/web-search-deepseek/src/provider.ts)

`configured_iff` 给出固定快照下配置标志与来源条目存在性的关系，已配置的空白字符串仍然会在授权时被拒绝。`candidate_exact` 说明候选在读取之前检查取消，并使用绑定时捕获的引用。请求头名称来自读取返回后的请求字段。对格式错误，固定调用方、引用名和拒绝类别，替换秘密内容会得到完全相同的错误码和消息。提供者自行抛出的异常会原样传播，另属一种可见结果。[授权与错误定理](KeyAuthorization.lean) · [凭据读取](../../upstream/packages/credentials/credentials/src/index.ts) · [认证候选](../../upstream/packages/account/deepseek-auth/src/index.ts)

字符区间和判定分支经 LemmaScript 翻译；诊断模板及缺省值取自 TypeScript AST；字符串裁剪、异步读取和服务分支在 Lean 中建模。数值列表表示 JavaScript 字符串迭代产生的码点，能保留孤立代理项。离线差分覆盖全部 ASCII 字符、空白边界、来源遮蔽、失败、读取前和读取期间的取消，以及读取期间变更引用和请求头。组合检查执行原装搜索、授权和凭据提供者代码，在 Fetch 入口比对地址、方法、重定向、完整请求头及请求体。URL 解析使用宿主观察值。[源码提取](extract-key-authorization.cjs) · [差分检查](key-authorization-compare.cjs)

### 替换原始 API key 后，搜索的哪些输出保持相同（D2）

`raw_keys_private` 比较两次原装搜索。固定搜索配置、账号服务状态、查询和调度，两次通过具名引用各自读到可用的原始密钥。这两把密钥的内容、长度、来源均可不同。定理给出的相等项包括传给会话记录器的 JSON、是否向 Fetch 分派，以及分派时的 URL、方法、重定向策略和 JSON 正文。两次实际使用哪把密钥写入认证头，分别由 `search_dispatch` 在其适用路由上给出。记录后的取消可以保留记录而阻止分派。[搜索非干扰定理](KeyAuthorization.lean)

`authorization_private` 从原装授权循环推导出两次尝试读到的引用或账号地址及次序相同，返回的种类、目的地、绑定引用、头名称和拒绝码也相同。候选顺序由请求的账单配置和已连接的路由决定。输入条件只约束此次 API-key 连接所绑定引用的读取状态：两边都可用、都缺失、以同一种格式原因拒绝，或抛出相同的提供者错误。其他引用的内容可任意变化。固定账号侧输入后，账号优先成功与账号缺失后继续读取 API key 两条路径均在结论内。对具名 API-key 候选自己的公开诊断，还可比较错误消息。此处的日志观察止于记录回调，正文按 JSON 值比较。工具随后展示的搜索结果、外部服务响应、HTTP 客户端和日志文件的最终字节是另外的出口。[授权非干扰定理](KeyAuthorization.lean) · [原装授权循环](../../upstream/packages/account/deepseek-auth/src/index.ts)

配对差分运行固定源码的搜索、授权候选、本地凭据服务与记录回调，使用相同查询、调度和独立的凭据表，捕获实际传给 Fetch 的参数。比较程序检查会话记录、请求正文字符串、认证头名称、读取次序和拒绝；在两次都使用不同 API key 发送时，还检查认证头值确实不同。账号服务返回值、记录接收端和 Fetch 为离线替身。该证明复用既有 LemmaScript 生成的账单选择和凭据校验，以及从源码 AST 提取的请求结构。[源码差分](key-authorization-compare.cjs)

### 从原始密钥到 web_search 工具结果（D2）

`raw_publication_private` 的输入是每个获准查询所用的原始凭据来源。只要该引用在两次读取中都返回可用的密钥，密钥的内容、长度和来源均可替换。固定公开配置、调度、后处理和监听器行为，并固定两次实际发送后各自观察到的响应，最终返回的工具记录、交给各监听器的内容和它们产生的警告相同。证明从实际授权决定推导出两次走相同的凭据分支，再接入已有的搜索结果解析、批次汇总和后处理定理。它允许接收方读取认证头，若接收方据此返回不同内容，定理的响应前提就不成立。[组合定理](SearchCredentialResult.lean)

`batch_private` 也覆盖了同类格式拒绝、凭据缺失和提供者故障。工具可能将被拒绝的凭据引用名或远端返回的错误细节显示给模型。两个不同的无效密钥若属于相同拒绝类别，使用的是由原装代码产生的相同诊断。提供者、账号或连接抛出的其他异常可能携带任意文本，比较时固定它们在 JavaScript 中的字符串表示及调用方的取消时序。原装工具传入 AbortSignal；等待凭据期间，提供者把操作自身拒绝的值重新包装为普通 Error。因此仅由存储抛出 DOM AbortError 时，工具报告 WEB_PROVIDER_ERROR；调用方实际取消时才走对应的 WEB_ABORTED 分支。观察项包括每个已记录查询的搜索日志、已结算查询是否触发账号失效、批次首个失败和工具返回的结果。此处沿用具名凭据、正常返回的搜索记录回调和原装结果管线这一范围。工具返回之后的提示词组装、会话文件编码与写盘另有验证边界。[搜索和错误处理](../../upstream/packages/web/web-search-deepseek/src/provider.ts) · [工具结果管线](../../upstream/packages/core/tools/src/pipeline.ts)

比较程序以两份独立的合成凭据存储运行原装工具、授权服务、搜索提供者及注册表的完成和通知方法，并在内存中捕获 Fetch、会话追加、工具返回、监听器交付和警告。用例覆盖单查询和批量去重、账号回退、账号 401、HTTP 错误、缺少结果块、无凭据、两类无效密钥、普通存储错误、存储抛出 DOM AbortError、读取期间真正取消、入参拒绝和执行前取消。它还检查实际接收的两组认证头值确实随可用密钥变化。错误模板来自 TypeScript AST，取消判断经 LemmaScript 翻译，跨模块的控制流和定理在 Lean 中组合。[源码提取](extract-key-authorization.cjs) · [配对差分](search-credential-result-compare.cjs)

### 搜索凭据替换与会话文件的实际字节（D2）

原装搜索在调用 Fetch 前记录 endpoint、apiVersion 和 body。Session 复制事件数据，按当前日志长度分配 seq，取当前时刻为 time，创建字段次序为 type、seq、time、data 的事件。Lean 从搜索请求和会话事件的 TypeScript 对象字面量提取字段顺序，并证明有序表示中的数据与授权模型所记录的 JSON 值一致。编码器按 JavaScript 的引号、反斜线、控制字符和 Unicode 规则构造 JSONL。独立的行编码入口以 JavaScript 字符串迭代器产生的数值为输入，可表示孤立的 UTF-16 代理项；与原搜索模型组合的定理沿用其 Unicode 标量字符串和非负整数表示，源码数值比较取 JavaScript 可精确表示的安全整数。[事件与编码定理](SearchJournal.lean)

对每个具名凭据搜索，两次均能读到可用密钥时，可独立替换原始值和来源。固定其他公开配置、时钟、调度、账号状态、其他事件、初始文件及批次边界。实际产生的记录才消耗序号；被拒绝的搜索不占用序号。默认 zstd 首次写入把头和非空事件批编码为两个独立校验帧；仅建头时只有一帧，后续每次调用 append 编码器生成一个事件批。对于相同的确定性压缩实现，任意有限次成功的文件写入后，文件字节和下一序号均相同。这个结论也适用于凭据缺失或拒绝类别相同的两次执行。日志的构造发生在响应到达以前，逐次记录的证明无需假设两次 HTTP 回包相同。文件历史仍要求其他穿插写入的行相同，服务端返回值若改变了其他类型的事件，需要另行验证。[凭据替换与文件历史](SearchJournal.lean)

配对差分运行实际 Session.append、固定 V4 格式目录、Node Zstandard、POSIX 首次建档、writeFile、sync、link 和后续追加。每次在空的私有目录中读取首写和追加后的真实文件，同时检查明文、帧数、字节前缀、最终文件及另一把密钥所得的文件。夹具固定会话时钟，在空目录中替代存储布局预检和跟踪回调。Lean 把当前校验压缩器作为 UTF-8 字节到字节的函数，差分另用实际压缩库核对。证明以成功的已调度写入为边界，文件系统兑现同步的能力、失败回滚和断电恢复属于其他性质。[源码提取](extract-search-journal.cjs) · [文件差分](search-journal-compare.cjs)

### 会话文件追加失败后的证据与重试（O2、D2）

已建档会话收到一批连续记录后，写句柄先取得文件原长度，再追加并同步。写入或同步失败时，DSH 先关闭追加句柄，再用另一个句柄把文件截回原长度并同步。只有持久化调用正常返回才会推进游标。Lean 从固定版本的 `appendLines` 和 `rollbackAppend` 语法树提取顺序、异常捕获、重新抛出和 finally 清理，保留聚合错误内的操作次序。LemmaScript 翻译游标更新，文件操作的效果由 Lean 手写。已证明在独占句柄、文件系统兑现成功操作、回滚与关闭成功时，失败尝试恢复原文件和游标。写入中到达的新记录留在缓冲区；任意有限次这样的失败后，一次成功排空所写的内容恰好是原批次加上依次到达的全部记录。[重试与队列定理](JournalRetry.lean)

固定公开输入、其他日志行、压缩器、每次提交的批次及故障位置，更换同一读取类别的搜索凭据，整个尝试历史中每次的文件字节、游标、错误操作和 I/O 调用顺序相同。部分写入以输入字节的任意前缀表示；失败的截断允许在截断生效前或生效后报错。该模型从已验证的写批次开始，要求无待修复的冷启动尾部，游标、长度与推进结果均在 JavaScript 的安全整数范围。文件字节指当前文件读数；断电后的磁盘状态、设备错误消息正文和其他进程改写另需建模。[故障语义](JournalIO.lean)

差分测试直接运行 DSH 的持久化与排空方法，在私有临时文件上取样。两种编码均包含写失败、同步失败、回滚、清理报错、重试及写入中的新记录。每次尝试后重新打开文件读取字节，并核对真实游标、调用与错误顺序，排空案例还核对缓冲队列。原装搜索的配对运行也在两种编码下先写入部分字节，再走实际回滚和成功重试，逐字节比较更换凭据前后的文件。[差分程序](journal-retry-compare.cjs)

### 从残缺日志冷启动、修复、追加到再次冷读（O2）

DSH 的 JSONL 写句柄打开既有会话时，游标取冷读所得的事件总数，其中已经包含从末帧抢救出来的完整事件。下一批非空记录先按这个游标逐项检查序号。通过后，写句柄依次截断残尾、回写抢救记录、写新批次；前两项各自在成功返回后清除自己的待办状态。空追加保留待办，序号错误在文件修复前被拒绝。Lean 从固定版本的 AST 提取步骤顺序，LemmaScript 翻译长度和序号判断，手工建模每个步骤对缓冲状态与文件的影响。部分追加或同步失败后，文件效果接到既有的回滚定理。[写句柄和重试](ColdRewrite.lean)

对已持有独占租约的同一写句柄，截断报错可以发生在改动文件之前或之后；事件批写入报错要求其回滚成功。最后有一次正常尝试时，任意有限次这类故障后仍可写入这批连续事件。默认 zstd 路径的组合定理从完整帧的解码结果、残帧实际释放的字节和经过验证的记录出发，算出重写后的物理文件，再把它交给第二次冷读。结果恰好包含原记录、抢救记录和新记录，次序与内容保持一致，第二次冷读的待修复尾部为空。明文 JSONL 路径另证按最后提交字节数截断再追加。证明要求 JS 游标与偏移在安全整数范围、文件系统兑现成功的操作、校验器接受规范记录，压缩编解码器满足逐帧往返条件。另证第二次启动时的一个关键边界：若实际读到的文件已经截去残帧，抢救记录尚未写回，新进程仅能读到原完整帧中的事件。第一次恢复进程此时仍持有的待回写列表属于内存状态。断电时未同步数据的具体落盘情况由文件系统决定。[组合定理](ColdReopen.lean)

差分沿原装写入口、句柄的真实追加队列和实际文件检查两种编码，覆盖无残帧、无可抢救记录、抢救一条和多条记录，以及带继承记录的会话。夹具提供已取得的租约、固定的布局和无竞争的注册表，独立进程再次打开文件，比较完整事件、继承边界，并查询两条新请求是否已记录。对含抢救记录的文件，在截断生效后、回写完成后也分别启动新进程核对可见事件。[差分程序](cold-rewrite-compare.cjs)

### 从 shell 工具授权到子进程启动接口（P1、P3）

固定版本的默认部署在 Windows 上装配 pwsh，在其余平台装配 bash。Lean 从当前调用的会话历史算出已有权限，再检查实际提交给子进程接口的模式。只要该模式发生变化，就能反推出本次请求的目标模式、非空理由，以及绑定到同一调用、主体和工具的审批。对于受限模式，提交还要求沙箱准备成功，最终的参数依次由同一个后端的配置、分隔符和原始 shell 命令组成，工作目录保留。提供者可缓存探测结果；若已缓存“没有可用后端”，后续受限调用无法提交启动请求。直接执行分支单独建模。[权限与启动定理](ShellLaunch.lean)

四种后端各有只读模式的参数定理。对 Linux 的 bubblewrap，进一步证明每个可写目录绑定都可追溯到规范化后的工作区或已配置且经验证的附加目录。Windows 的工作区写模式另证工作区与会话临时目录的 SID 参数来源。静态参数与模板取自固定版本 TypeScript 的 AST，LemmaScript 翻译模式和后端选择中的纯判断，Lean 手写缓存、失败、时序结果与参数组合。路径解析、系统探测、权限授予和操作系统对配置的执行仍依赖宿主。[后端配置定理](ShellProfiles.lean)

差分运行原装工具入口、作业启动闭包、shell 执行器、沙箱选择与配置构造。夹具控制作业调度、宿主返回和取消发生的阶段，记录传给子进程接口的参数。证明和差分的终点均为启动请求交付；操作系统能否创建进程及其执行效果属于下一层。[工具入口差分](escalation-compare.cjs) · [子进程接口差分](shell-launch-compare.cjs)

### Windows 工作区和私有临时目录的授权来源（P1）

DSH 对工作区缓存一份长期写授权，对每个“会话、规范工作区”组合缓存一份临时授权。Lean 从一个空提供者开始，允许成功调用与任意次数的失败交错。对一个交付的临时目录，定理给出首次登记它的具体历史位置。那次调用已通过工作区准备，查到该组合还没有临时授权，并成功创建临时写授权、把它应用到该目录。临时授权准备失败时可以保留已成功登记的工作区授权。每次复用前仍须重新通过系统临时目录位于工作区外的检查。[授权来源和启动参数](WindowsGrant.lean)

工作区和临时目录的 Windows 安全标识符（SID）都从路径摘要提取两个小端整数。源码 AST 给出摘要输入、字节偏移和字符串模板，LemmaScript 翻译子标识符的数值运算。两个子标识符均在 1 到 1,073,741,823 之间。临时目录标识多一个固定字段。因此对于任意路径，即使底层哈希输出完全相同，工作区 SID 和临时目录 SID 仍然不同。同一类 SID 的唯一性需另行论证。[SID 定理](WindowsGrant.lean)

组合定理还跨过启动器的参数解析，追到 Windows runner 对 `AclSandbox.spawn` 的调用。对于原装带会话的工作区写模式，runner 校验两个目录、重新推导两个 SID，并检查沙箱初始化及 TMP、TEMP 的设置结果。条件全部通过时，交付的命令和参数保持原值，构造沙箱时提供的可写工作区、私有目录与 SID 均来自同一次授权路径。只读模式另证可写目录为空，且未指定写 SID。无会话的工作区写模式则由 runner 自行创建私有子目录，从该子目录推导临时 SID，并要求沙箱自行管理授权。组合定理以交付的启动器前缀确实启动本版本 runner、两个进程使用同一摘要函数为条件。[runner 定理](WindowsRunner.lean)

差分运行固定源码的 SID 函数、授权准备、启动器参数构造、runner 解析与 main。使用 Node 的真实 SHA-256、编码和 Windows 路径运算；Windows 文件系统、授权调用、环境写入与子进程由内存夹具提供。Lean 把 SHA-256 视为确定性函数，把 JSON.stringify 编码的两个字符串直接作为缓存键，以 Lean String 表示 Unicode 标量序列路径，并以外部调用的返回表示目录检查、授予和初始化结果。源码到 Lean 仍依赖提取器、手工翻译与差分。测试和定理观察到工具提交的子进程调用，原生令牌和 Windows 内核访问决策仍在此证明之外。[授权差分](windows-grant-compare.cjs) · [runner 差分](windows-runner-fixture.cjs)

### Windows 受限令牌、进程创建和线程恢复（P1、P3）

对固定版本 Windows 的带会话工作区写调用，组合定理从实际提交给 runner 的参数推导到 `CreateProcessAsUserW` 的请求。如果此前会话只读，这次提交的模式变为工作区可写，定理给出本次调用的目标模式、非空理由、绑定的审批答复以及工作区和私有目录两笔授权的来源。传给进程创建接口的句柄正是本次创建受限令牌返回的句柄。命令行由原命令和全部参数逐项引用并连接，工作目录取 runner 在启动子进程时获得的 cwd。[从单次审批到原生接口](WindowsNative.lean)

只读模式下，令牌请求的限制 SID 列表为登录 SID 和 Everyone。带私有目录的工作区写模式按顺序再加入工作区和私有目录 SID。两种模式均带有禁用最大权限和写限制标志。准备成功还要求低完整性设置成功、默认 DACL 设置成功以及父令牌句柄关闭成功。工作区写模式对临时目录和每个可写目录分别做两个方向的规范路径包含检查。只有目录均存在且两次检查都报告不包含时，才可能提交原生创建请求。目录关系由本次调用的稳定 realpath 和 Windows 相对路径结果给出。[路径、令牌和创建条件](WindowsNative.lean)

在原装继承标准流的路径上，创建参数含 `CREATE_SUSPENDED`。只有进程创建成功、取到进程和线程句柄、向先前设置了 kill-on-close 标志的同一个 Job 添加此进程成功后，程序才会请求恢复这个线程。恢复失败时仍可观察到先前的创建请求。返回进程 ID 还要求恢复调用返回成功。定理分别观察创建请求、加入 Job、恢复请求和正常返回。[创建与恢复定理](WindowsNative.lean)

LemmaScript 翻译模式、路径关系和原生返回码的判断，AST 提取器固定实际调用、参数布局、标志和 SID 顺序。Lean 手写异常短路、句柄传递和命令行引用。差分从固定源码的 runner main 调用真实 AclSandbox、令牌构造、完整性设置、默认 DACL 合并、进程启动和 Job 生命周期函数。使用 Node Buffer 核对传递给绑定的字段，在 Win32 调用处记录参数并注入结果。覆盖只读、由提供者管理授权和由 runner 自行管理授权的三条路径。模型面向每次 runner 调用的新沙箱实例；SID 查询、路径解析、权限写入及内核所报告结果以宿主输入表示。Koffi 与 Windows 内核实际如何执行访问检查、解释命令行和调度线程仍是外部假设。[源码提取](extract-windows-native.cjs) · [离线差分](windows-native-compare.cjs)

### DSH 权限缓存写盘后的可见状态

固定版本的基础组合启用 storage-json，session_projcache 域为每个会话保存一份 JSON 文档。KvTableImpl.put 等待后端成功后才修改内存，writeAtomic 在 rename 成功后还会等待目录同步。PolicyPublication.lean 手工翻译这两个异步函数在单个会话槽上可见的状态变化。该模型区分替换前失败、替换后返回失败、后端确认成功三种结果。

prefix_writes_replay 证明，从空缓存开始，只要候选记录取自同一会话日志的检查点，就算各次写入选择的前缀长短无序、写入结果各异，读取内存或重新开表后，补放日志得到的 sandboxMode 都等于全量重放。已有 PolicyPersistence 模型给出正常会话写入和冷恢复回写所产生记录的前缀性质。外部改写文件、断电后的文件系统语义以及日志本身的授权来源仍需独立证据。

policy-publication-compare.cjs 在临时目录运行固定源码的域写队列、每记录 JSON 后端、原子替换和权限恢复。测试在 rename 前以及目录同步处引入确定的 I/O 错误，分别读取内存与重新开表的记录，对照各自的检查点序号和补放后的沙箱模式。目录同步失败项模拟该调用拒绝，文件读写和成功的重命名实际执行。

PolicyHistory.lean 进一步把检查点的生成接入上述结论。模型的输入是追加到会话的事件、在线写和冷读取回写的时机、写盘结果。在线快照用当前投影单元追赶日志，冷读用内存中的旧行恢复后取快照；挂起的在线快照可以在更新的记录之后才进入存储。generated_replay 从空状态证明两种读法恢复同一个全量重放结果。recovered_has_last_writer 进一步定位会话日志中最后一次设置该模式的事件。适用前提是同一会话生命周期、连续的日志、已注册的沙箱投影和本进程管理的缓存。对原装 /permission 命令，command_survives_publication 将一次具体编辑在命令输出中的位置、目标会话对象、授权策略和选定的预设接到恢复结果；这要求后续事件没有再次设置模式。对于只有日志、无法识别入口的记录，发起人身份仍需单独证据。

同一个 JSON 对照脚本调用固定源码的 write 和 coldSnapshot，安排两个在线写在不同的日志位置取快照，并控制它们等待的 flush Promise，让后发请求先提交。脚本还覆盖冷读回写、flush 拒绝、重命名前后报错，在每次写入结束时读取内存和新开文件，核对检查点序号、保存的模式和最终恢复的模式。这里控制的是 flush 的完成时机；磁盘上的会话事件日志由独立的 JSONL 写入模型覆盖。

### 远程预设切换与权限恢复

PresetHistory.lean 将参数验证后的 permissionPresets/set 授权与运行中的缓存读写连接起来，范围为同一会话生命周期。writes 复用 switchLog 的参数、会话查询、资源授权、预设选择和部分写入模型。每个已提交事件占据一个日志位置，包括没有改变沙箱模式的预设名称和审批策略事件。证明用的来源标签记录调用当时的授权输入，磁盘上的 DSH 事件并不保存这些标签。

rpc_history_last_authority 接受一系列远程调用及缓存操作，从空缓存开始。对恢复出的显式模式，定理定位最后一次写入该模式的 RPC 在操作序列中的位置以及这次调用内的事件位置，同时给出会话 ID、对应的授权检查、请求选中的预设和原来的沙箱设置。Auto 写入还须通过调用时的准入检查。对于混有其他写入入口的日志，recovered_source_at 保留其他入口的来源，允许在两条日志事件之间穿插任意缓存操作；该结论要求模型记录与会话实际追加事件顺序对应。

preset-history-compare.cjs 将固定版本的 gateway、setPreset、Session 对象与投影缓存放在同一组对照中。检查比较完整事件顺序、缓存序号、存入的模式及补放后的模式，覆盖不同会话、权限拒绝、部分写入、重复选择、Auto 拒绝和较早快照晚提交。该对照使用内存键值表；JSON 后端和文件同步的独立对照见 policy-publication-compare.cjs。

### 会话恢复后的审批策略与请求

固定 DSH 的 approvalState 投影有两个字段。policy 保存最后一次显式设置的审批策略，初值为空。turnOpen 保存当前是否在回合中。extract-approval-projection.cjs 从固定源码 approvalStateDefinition 的 AST 提取初始回合状态和各个返回分支对 turnOpen 的更新，再交给 LemmaScript 翻译。policy 字段复用原有的源码提取。共同的缓存历史模型现在接受投影的初始值与更新函数；原沙箱定理继续使用相同的入口。

ApprovalProjection.lean 证明两项字段恢复后都与同一日志上的全量重放相等。对于 permissionPresets/set，显式审批策略可以追溯到最后一次实际写入它的已授权 RPC 及调用内的位置。一个切换若只写到了沙箱字段，之后即使提交了挂起的缓存写，审批覆盖值仍是请求前的值。没有覆盖值时，服务使用部署设置，设置缺省时使用 ask。

request_grant_iff 把恢复出的投影接到 request 和 decide。服务在请求入口读取 turnOpen，追加 approval/asked 后才采样 policy，中间可有同步监听器追加事件。模型保留这两个读取点。得到 allowed-once 要求入口回合已打开、两次审计追加均成功，决策时策略允许询问且答复有效，取消和监听器异常均未生效。该结论覆盖同一会话对象的连续日志与投影，缓存文件的崩溃持久性仍依赖文件系统。

源码对照运行真实预设、投影恢复和审批请求方法，检查切换中断、已保存或缺省策略、回合开闭、询问后改策略、审计追加失败，以及 JSON 替换后目录同步报错时内存和重新开表各自可见的两项字段。

### 会话恢复后的审批与工具执行（P1、P2）

`guarded_approval_entry` 给出走询问分支时工具体进入一次的充要条件。它把同一会话的日志恢复、两次审批状态读取和两次审计追加接到工具管线。拿到 `allowed-once` 后，管线先扫描全局守卫，再从最远祖先到当前 agent 扫描作用域守卫。首次拒绝或抛错会阻止分派。要进入工具体，还需要通过取消检查、执行监听器转发，以及工具定义查找。每次准备结果最多进入一次工具体。

LemmaScript 翻译固定版本结构化子任务守卫的放行条件和拒绝消息。注册表遍历、提前返回和异常由 Lean 逐步描述。定理以实际父链、各活跃迭代器访问到的回调结果和执行监听器的转发行为为输入。`child_final_state_blocks` 证明一旦扫描包含该守卫，已经提交结果或正在等待外层确认的子任务都不能再进入工具体。假设回调终止。对任意第三方回调的内部行为及操作系统副作用，结论止于工具体入口。

源码对照在两份恢复历史上分别运行 14 个用例。它调用 DSH 的审批服务、守卫注册表、结构化结果处理、工具管线和 Cordis 执行监听器，工具体只递增计数。用例检查等待审批时注册和撤销守卫、祖先与兄弟作用域、结构化结果暂存与外层失败、直接放行、审计失败、执行前取消和工具定义缺失。

### 哪个工具结果可以完成结构化子任务（P1、P4、O3）

DSH 在本地子任务指定输出 schema 时安装结构化结果工具。工具体先调用校验器，再检查子任务收件箱中的 nextStep 和 nextTurn 都为空，随后按本次执行对象暂存参数。暂存期间新的 steer 和 followup 已关闭，工具守卫此时仍可放行。成功的直接调用结果可以提交相同对象下暂存的值。嵌套调用先等待外层工具的最终结果，只有匹配父令牌的成功通知可以提交该待定值。匹配的失败通知会清除待定值，其他令牌的通知保持状态。提交后，后续通知始终保留第一次提交的值。

[StructuredCapture.lean](StructuredCapture.lean) 的 `reported_value_origin` 从全新安装开始，涵盖任意有限顺序的提交和结果通知。它从本地结果的 structured 字段反推对应提交、内层成功，以及嵌套时的外层成功，三者按实际先后出现。没有结构化值时，本地结果收集器把 completed 改为 error。`committed_blocks_continuation` 将任意后续历史接到已证明的工具入口，只要这一次守卫仍在扫描范围，直接放行和用户批准都无法再次进入工具体。

提取器把固定源码 tools/result 回调的 if、提前 return 和状态更新转换为有限动作并送入 LemmaScript，同时提取输入开关、两级队列条件和结果选择。Lean 用独立的执行对象标识与父令牌表示 JS 身份，用键值表实现 staged 映射。校验器的返回值、工具结果通知的到达、已有 stopReason 和激活实例是证明的输入。源码对照使用原校验器、收件箱条件、工具管线最终化、Cordis 结果通知、输入投递和本地结果收集方法。在重复使用同一公开 callId 的情况下检查重试、过期通知、重复通知及嵌套父令牌错位。停机后从文件重建激活及外部 provider 的结果仍有各自的验证边界。

### 子任务收尾时三处结果各自说明什么（O1、O3、D3）

[ChildSettlement.lean](ChildSettlement.lean) 从同一激活的结果读取和资源释放出发，分别描述父通知、subagent/end 的初始载荷以及 activation.result。读结果失败时，回执以原错误拒绝。读结果成功而仅释放失败时，清理 promise 拒绝，结束事件使用 error 并省略最后消息，回执仍返回收集到的结果。对本地子任务，收集到 completed 且两个待处理队列都为空时，父通知与回执可以保留 completed。如果有待处理输入则二者改成 error，原输出和结构化字段仍保留。结束事件为 completed 当且仅当结果读取成功、原因为 completed 且释放成功。

父通知只尝试面向已经受理、配置为向父任务交付的激活。管理器按最后一个祖先 ID 查找直接父任务，并检查它存活且仍属于同一个根对象。根正在关闭时采用 inject，其他情况下按父任务是否空闲选择 queue 或 steer。正文只选择非空文本块。省略结束正文时仍会附上可序列化的结构化值。notice_value_origin 与 receipt_value_origin 将这两处的值追溯到同一结构化激活的执行对象和父令牌。close_starts_once 针对同一个激活对象：先保存关闭 promise，再启动释放，使后来的请求及重入复用同一次释放。

提取器从固定源码取得降级条件、父任务筛选和路由、文本过滤与关闭门控，交给 LemmaScript。Lean 显式表示异步结果、释放和回执，父 ID 与根身份取自该激活。源码对照让真实 manager、消息构造和生命周期发布器消费前一组工具结果历史，观察释放、父通知尝试、结束事件、回执的顺序。对照也覆盖父通知失败和单个结束监听器抛错。模型描述发出时的事件载荷与投递决策，假设底层登记表删除、容量释放和事件枚举正常返回。它无法从发送尝试推断消息在父会话中落盘，也不保证子任务的外部副作用成功。

### 父会话何时有了子任务通知的持久记录（D3、O2）

父任务收到子任务的结算通知后，DSH 先检查投递条件和收件箱中的消息 ID，再向父会话追加一条 `agent/inbox/spliced`。会话观察者按会话 ID 查找写句柄，把事件的独立副本放入该句柄的缓冲区。若没有安装存储后端，或已申请的写句柄尚未被接管，`flush` 仍可能正常返回，此时磁盘上可以没有会话文件。

`parent_flush_has_notice` 证明，在通知成功追加、父会话拥有对应写句柄、覆盖这条通知的刷新成功时，新确认的记录中恰好在先前待写记录之后出现这次通知。它保留直接父会话、子会话和消息 ID。`synced_position` 给出该批次写入和文件同步成功的条件，首次建档还包含链接发布和会话目录同步。`synced_structured_origin` 把通知中的结构化字段追溯到同一次子任务激活的结果历史。[父通知定理](NoticeJournal.lean)

源码对照在临时目录中使用 DSH 的普通 JSONL 和 zstd 两种编码。它在首次建档、追加同步失败和重试成功后分别重新解码文件，核对文件头和完整事件前缀。定理覆盖选定事件字段、队列和写入确认顺序。格式编解码器的普遍正确性和操作系统断电后的行为仍属于信任边界。对照使用已取得的写权限，并控制父任务唤醒后的调度。[对照代码](notice-journal-compare.cjs)

### 重启后能否按原位置读回父通知（D3、O2）

`flushed_notice_readback` 从父会话成功接收子任务通知开始。对应写句柄接管且刷新成功时，定理逐批拼接写入确认的内容，再通过当前 V4 格式的冷读模型扫描。文件头中的会话 ID 必须等于请求的父 ID，路径必须匹配根据文件头得出的规范路径，或两个路径经 realpath 解析得到相同结果。满足条件时，读回的通知仍在“原已确认记录数 + 原待写记录数”的零基位置，子会话 ID 和消息 ID 与本次投递相同。即使内容字节相同，身份检查失败也会使此次冷读拒绝返回该记录。[冷读定理](NoticeRecovery.lean)

范围是普通 JSONL 或完整 zstd 帧、已取得并接受的当前格式文件头、冷缓存、读取期间取得的同一份物理快照。编码器需逐批保留明文，V4 单行解码和结束校验需接受该历史；这些在定理中列为前提。源码对照使用真实写入文件、DSH 存储读取和会话恢复，覆盖等价路径、复制出的另一文件、请求 ID 不符，以及最终刷新后另起 Node 进程读回完整事件。压缩、系统调用和机器断电后的存储语义仍是外部依赖。[源码对照](notice-journal-compare.cjs)

### 两个会话复用同一个日志缓存时能看到什么（D3、O1）

DSH 的 JSONL 后端按会话 ID 查缓存。读取当前格式时，条目还须是 current 且文件修订号相同。历史格式的 prepared 条目须通过相关文件校验；在这个等待点，其他调用可以更新、删除或替换缓存。成功时调用返回校验前取出的对象，失败时按该会话 ID 删除条目。正常写入、仅写文件头和截断残尾都会在第一次等待磁盘操作前使对应条目失效。

`hit_origin` 证明对从空缓存开始的任意操作历史，每一次命中返回的完整快照，都来自此前以该请求 ID 登记、且文件头 ID 匹配的快照。`session_noninterference` 比较两次执行：固定会话 ID、状态、修订号、调用顺序和校验成败后，任意改变其他会话的快照正文，本会话观察到的命中、未命中、拒绝及命中时返回的正文逐项相同。结论包括在校验等待期间发生替换的情况。冷读取得的有效事件序列入缓存后，以同一修订号立即重读，任意位置的事件都保持一致。[缓存归属与会话隔离定理](StoredMemo.lean)

提取器把两个当前格式读取入口和历史格式入口的命中条件以及缓存容量交给 LemmaScript。Lean 描述 Map 的顺序、淘汰、失效和等待中的读取。对照使用固定源码的方法，显式调度历史校验；当前格式另用真实 JSONL 与 zstd 文件核对对象复用、淘汰和修订变化。观察范围限于缓存结果和正文，读取延时、异常文本、修订号泄露的信息及外部文件系统行为另计。修订号来自 stat 元数据；定理没有要求它唯一标识文件内容。[源码对照](stored-memo-compare.cjs)

### Pi 启动时，加载项目扩展的信任来自哪里（P3）

`import_authority` 把原装 Pi 对动态加载器的顶层调用接到了真实的信任选项和保存历史。条件为启动无目录缓存、两次探测都发现受保护资源、使用默认 ask 策略且没有外部扩展代答。若导入路径没有启用的用户级或内置候选与之匹配，则要么最近祖先存在肯定决定，要么这次交互选择了一个允许项。保存的决定可追溯到两种来源：初始文件中的条目此后从未被更新，或同一路径等价类最后一次写入允许，写入来自对应的 UI 选择或满足交互重载的隐式保存条件。[授权来源与导入定理](PiTrustStore.lean)

“信任父目录”提交两个更新：先保存父目录允许，再清除当前目录的所有等价键。因而子目录原有拒绝也会被清除；下一次沿目录向上查找将选中已授权的父目录。“仅本次信任”在当前提示返回允许，不往文件写授权。LemmaScript 翻译了源码中的选项、显示标签、可选条件及写入决策。Lean 描述逐项更新、键排序、最近祖先查询和多次提交。对照使用真实文件、固定版本的锁库和独立的 Node 读写进程。动态加载器的调用在获取路径处记录，扩展代码用测试替身代替。定理要求路径解析在所述读写间稳定、文件读取成功，且参与的写入持同一把有效锁并正常完成。重载的检查和保存分别获取锁；检查结果描述读取当时的状态。写入使用 writeFileSync，断电后文件完整性仍是外部条件。[源码与真实文件对照](pi-trust-store-compare.cjs)

### Pi 同一进程再次打开项目时采用哪个决定（P3）

原装 CLI 为每次启动创建一张目录信任表。创建运行时先读取原样的 cwd 字符串对应的缓存，再探测项目资源。命中缓存时直接采用其布尔值，包括缓存的拒绝；在这个分支不会读取 trust.json 的目录决定。受保护目录首次未命中时，先关闭项目信任，再调用异步 resolver。只有 resolver 正常返回才更新该目录，后续服务创建失败不会撤销已经执行的写入。

`cache_exact` 证明，同一键得到最后一个成功写入的回调结果；两个运行时先后发起但相反顺序完成时，以写入顺序为准。`cached_import_authority` 把缓存命中时发生的顶层导入追溯到原回调启动时的缓存未命中和当时的授权依据。除可由启用的用户级或内置候选解释的导入外，肯定决定来自原回调读到的肯定文件记录（可继续追溯到保存历史），或当时无记录且用户选择允许项，或当时无记录且复查时已没有受保护资源。当前文件的决定可以和原决定不同。[进程缓存与扩展导入定理](PiTrustCache.lean)

源码对照使用固定版本的 CLI 运行时工厂、信任解析器、真实临时信任文件和资源加载器方法。测试控制 UI 回调完成次序，核对后完成的允许或拒绝、回调抛错、其他目录、原始路径字符串不同的别名，以及新进程级缓存的初始状态。资源候选与动态导入使用可观察的测试替身。结论限于无显式覆盖、无扩展代答的默认 ask 配置，假设传入的文件历史对应原回调读取时的快照；定理只涉及 Pi 管理的顶层导入。[源码对照](pi-trust-cache-compare.cjs)

### Pi 项目信任如何影响会话的系统提示（P3）

默认自动发现依次检查项目与全局的 `SYSTEM.md` 和 `APPEND_SYSTEM.md`。当两次发现均在项目不受信任时执行，只修改这两个项目文件的存在性、路径、正文或读取结果，最终结构化系统消息的 `preamble` 和 `addendum` 均保持相同。如果在命中进程目录缓存的启动中，仅修改项目文件就改变了任一字段，可以追溯到同一 cwd 的原授权回调。授权依据以回调当时的记录、交互或资源复查为准。[系统提示定理](PiPromptFiles.lean)

发现决定复用 LemmaScript 翻译。读取、去除一个 BOM、空值回退和最终字段封装由 Lean 单独建模。源码对照运行固定版本的发现方法、reload 中处理系统提示的连续语句、会话重建方法和最终字段构造器。文件系统用可控读数模拟，包含发现后文件消失和读取报错时回退到所选路径字符串。结论固定全局读取结果，限于默认自动提示渠道；项目上下文文件、技能、自定义提示覆盖、文件系统别名及提供商线上请求均在此次定理范围之外。[源码对照](pi-prompt-files-compare.cjs)

### Pi 项目系统提示到 DeepSeek 请求（P3）

固定本次刷新前的消息历史、全局文件、其余上下文和工具配置。仅改变未受信任项目的两个自动提示文件，刷新得到的有序补丁保持相同，包括完全无需发送补丁的情况。对于用户文本与系统文本组成的历史，`denied_request` 证明两款原装 DeepSeek 模型发出的所有 system 消息正文及顺序相同。系统消息可带任意有序的普通节名更新或删除，节名遵循内建非索引名称，文本按 Unicode 标量建模。缓存启动时如观察到不同，可追溯到该目录的历史授权。模型显式区分自定义开头和内置开头；二者即使正文相同，是否附带内置工具、规则和文档仍取决于是否选用了非空自定义提示。[请求定理](PiPromptRequest.lean)

Flash 合并历史补丁后至多发送一条系统消息。V4 Pro 保留中途系统消息，更新和删除分别带有标记；以前非空的首条系统消息仍会出现在请求中。性质要求此前历史相同。LemmaScript 翻译了固定源码中的模型选择、更新/删除文案和分隔符。Lean 描述剩余的有序补丁、回放和渲染。其余上下文段和默认工具文案作为固定输入。自定义覆盖、代理修改、助手/工具交错对消息排序的影响以及服务端行为另计。

离线对照从资源加载、会话重建和下一轮刷新运行到 DeepSeek 适配器与锁定版本的 OpenAI SDK，在 Fetch 入口读取序列化请求。222 次请求逐条对照 Lean 算出的系统消息，另对其中 72 对固定历史的未授权替换比较完整请求体。包含空历史、用户先发言、旧段覆盖/删除/重加和没有变化的重载。测试使用合成凭据和进程内 Fetch。[源码与请求对照](pi-prompt-request-compare.cjs)

### Pi 工具调用与系统提示交错时的授权和顺序（P3）

DeepSeek V4 Pro 会把夹在工具调用和结果之间的系统消息延后。结果缺失时，Pi 可先补一条工具结果；一条失败或取消的助手消息也可能整个跳过。`system_order_exact` 对任意长度的历史证明，经过源码回放后，每个原始系统消息出现的次数和相对顺序均保持。`leading_system_exact` 刻画哪个原始系统消息占据转换数组首位。`pro_render_exact` 进而直接用原历史算出请求中的系统正文：只有首位系统消息按完整提示渲染，其他系统消息按更新渲染。成功但内容为空的助手消息仍占据转换数组的位置，即便适配器稍后省略该助手消息。[回放顺序与渲染定理](PiPromptReplay.lean)

两款原装模型现均允许历史中穿插助手调用与工具结果。固定历史、其他提示源与工具配置后，改变未获信任项目的两个自动提示文件，保持 system 正文及顺序；缓存启动时若发生变化，可继续追溯到先前同 cwd 的肯定回调。证明复用了从 TypeScript AST 提取的回放控制流、LemmaScript 的终止状态与调用标识判定。通过 `tool_evidence_independent` 还证明了，保持消息角色、终止原因和系统提示输入时，即便任意替换助手的调用列表以及真实工具结果的标识和名称，system 正文及顺序仍不变。工具名称、调用标识和对应关系可以重复；跨模型标识转换由固定函数提供。观察范围为 system 文本，系统正文以解码后的文本为输入，其余上下文和工具的公开声明固定。自定义覆盖、线上服务端与无效 UTF-16 不在此次结论内。

224 次额外 SDK 请求覆盖两款模型的 14 种交错历史以及针对性的工具证据替换。每次分别对照系统消息原始序号、首位是否为系统消息和 Fetch 请求中的 system 正文，共 672 项。另对其中 72 对未授权文件替换核对整段序列化请求体。4 对仅改变工具调用与真实结果的输入则产生不同请求体，但 system 消息保持相同。夹具包含等待中的真实结果、未返回结果、重复和冲突标识、跨模型重写、仅在适配器层省略的助手消息及伪装成提示更新的普通工具结果文本。[混合历史对照](pi-prompt-replay-compare.cjs)

### DSH 从凭据文件的 refs 到设置页响应（D2）

对版本 1 文件，YAML 成功解码后，提供者逐项检查 `refs`。名字不合法、值类型错误或字符串为空时，最先遇到的错误决定整个结果。错误类别和消息由文件路径、键名及校验类别决定；先前有效项的内容和后续各项都不会进入消息。监视器保留原缓存、发出失败警告，不发布本次引用更新。固定版本的设置写入先在锁内重新读取文件，同一种错误会阻止渲染和替换；在锁正常释放时，原装网关拒绝响应和 Models 设置页消息可以从这条错误推得。[文件校验、锁内写入与 RPC 定理](CredentialRefFile.lean)

对成功且新鲜的读取，缓存获得文件中的引用值。设置页可观察来源与规定的掩码，订阅者可观察哪些引用发生了变化。两次运行保持有序键名、每个键和旧值比较的结果、所查询凭据允许公开的掩码及来源时，引用更新通知和设置页视图相同。长密钥的公开首尾和短密钥的长度属于此处明确允许的披露。

LemmaScript 从固定源码翻译了校验分支、异常类别和错误文案。Lean 描述有序扫描，并接到已有的刷新、原子写入和设置网关模型。差分对照使用固定 YAML 2.9.0、真实临时文件和无争用文件锁，通过原装网关调用设置接口。36 个文件场景覆盖缺省或空节、非映射、错类型、多个错误的先后、普通和特殊键名、YAML 别名和密钥掩码。定理以成功解码后的字段为输入，固定文件权限检查与读取成功、文件在缓存后发生变化；成功读回的结论假设 records 校验通过，模型聚焦引用通知，忽略其他顶层字段的额外警告。同一次对照发现一个读写差异：显式 `refs: null` 可以读作空表，但新增项会被 YAML 路径编辑器拒绝，删除不存在的项则无操作。若整个引用节是指向映射的 YAML 别名，读取得到映射，设置或删除其中已有项也会在该别名节点被拒绝。已对固定版 YAML 的路径错误分支建模并核对真实文件在拒绝后保持原样。YAML 解码器本身、解锁失败及其他 I/O 错误各有独立边界。[源码与真实文件对照](credential-ref-file-compare.cjs)

### DSH 本地凭据记录的读取与可见信息（D2）

版本 1 凭据文件成功解码、前面的 `refs` 检查通过后，提供者依次检查 `records` 中的地址和带类型标记的记录。对结构为 `kind: grant` 加 `payload` 的记录，Lean 用带对象身份的有限图表示载荷，证明接收条件等价于所有路径只经过普通对象或数组、路径上没有重复身份、每个叶子均为可接收的 JSON 标量。这个条件允许两条路径共用一个子对象。保持图结构和字段顺序时，替换任意深度的字符串保持首次错误的类别及消息。对全部已接收记录，只要键名、次序和记录类型相同，列表和单条描述暴露的键名及类型也相同。刷新时任何一条记录被拒，旧缓存保留，本次不发更新通知。[Lean 定理](CredentialRecordFile.lean)

源码抽取覆盖标签、字段白名单、诊断构造器及遍历的容器条件。Lean 手写有序遍历、JS 对象身份及路径上的访问集合。差分对照从同一份 YAML 解码结果独立编码输入，再与固定 DSH 文件监视器、记录接口和写请求被拒时的设置响应对照。模型假定普通未修改的原型和稳定的属性读取；YAML 解码、JS 调用栈及资源耗尽位于边界之外。未知的 `kind` 会原样经 `JSON.stringify` 写入错误消息，模型把它正常返回的序列化结果作为输入。错误中还可能包含地址和字段名，因此载荷字符串的保密结论只针对已识别的 grant 校验路径。[源码抽取](extract-credential-record-file.cjs) · [原生对照](credential-record-file-compare.cjs)

### DSH 本地凭据记录更新和冷启动读回（D2）

`modifyRecord` 持锁重读文件成功后，更新回调拿到锁内快照中的当前记录。回调返回 `undefined` 时直接返回该记录。回调抛错或返回无法接收的记录时，本次更新不渲染、不替换目标文件，也不发布提交通知。锁内重读本身可能已更新旧缓存并发出自己的通知。回调返回通过校验的记录后，只有渲染成功且原子替换发布了文件，才会尝试通告。通知回调或随后解锁失败时，前面的提交仍然有效。[从锁内读取到提交](RecordMutation.lean)

对类型正确的 API key 记录，密钥可省略，提供时必须非空，环境变量名须符合凭据引用语法，每个值都非空。保留空值状态，替换密钥和环境变量值保持首次校验结果及报错。若编解码保留记录标签、字段名和原字符串，重读会保留密钥和环境变量，名称为 `__proto__` 的变量会在读回时被滤去。对 grant，若编解码保持载荷的标量内容、容器类型、共享关系和有序字段，定理允许冷读取时对象身份全部重新分配。其余记录和地址也通过校验时，冷启动会安装整份新快照。[读回、对象重新分配和整份快照定理](RecordMutation.lean)

校验条件和诊断取自固定源码，另外校对了锁内各操作的语法树顺序。Lean 显式描述有类型的回调结果、YAML 解码后的字段、文件提交和缓存更新。定理假定回调不在原缓存对象上通过别名就地修改，编解码关系、锁的排他性和操作系统是外部边界。297 次差分对照涵盖 41 个单次调用场景和 1 个真实锁竞争场景。后者由两个独立 provider 实例写同一个临时文件，只有第二个实例在排他创建上遇到竞争并进入重试后，才让第一个实例完成更新。对照同时检查第二个回调看到的值和最终文件中的值。[源码抽取](extract-record-mutation.cjs) · [差分对照](record-mutation-compare.cjs)

### Pi 发给 OpenAI Responses 的工具声明（P1）

原装适配器从会话历史选出工具、编译参数声明，再构造请求正文。对 `tools` 和 `tool_choice`，定理给出整个构造过程中最后一次写入的来源。每次合并中，请求采样参数的同名字段优先，其次是选中的思考级别配置，再其次是模型采样配置。基础 `tools` 来自编译后的工具列表，基础 `tool_choice` 来自调用选项。简单入口 `streamSimple` 先用原始思考级别合并一次，再把整个结果传入请求构造器参与第二次合并。第一个结果里已经存在的字段在第二次合并时仍有请求级优先权。

当采样配置均未覆盖 `tools`，成功编译并出现在最终列表中的工具保留所选历史的名字与顺序。对于启用严格模式且成功编译的 JSON Schema，最终声明保留 `strict: true`，参数对象关闭额外属性并列出全部属性名。若采样配置显式写入 `undefined`，该字段在序列化时省略。写入 `null` 或空数组则分别发送 `null` 或空数组。这一结论针对提供商看到的工具声明。本地工具体能否运行另由本地注册表、当前可用工具和执行守卫决定。[请求字段与发送定理](PiRequestTools.lean) · [本地工具入口定理](PiInvocation.lean)

验证复用了固定 TypeScript 源码生成的 Lean 请求构造器，按原语法树中的赋值块拆分，逐块证明其对这两个字段的影响。21 个离线发送样本产生 231 项额外对照，比较合并前后的自有属性、有效思考级别和 SDK 实际交给 HTTP 分派器的 JSON。样本覆盖配置层冲突、明确省略、空数组、严格声明、重定向和两类登录凭据。定理范围是固定 OpenAI Responses 路径、成功转换的普通数据对象及既有 JSON 序列化模型。更换请求的自定义回调、远端如何解释声明及其他提供商不在此结论内。[源码翻译](extract-pi-body.cjs) · [SDK 差分对照](pi-request-tools-compare.cjs)

### Pi 从会话分支恢复模型上下文（D3）

`SessionManager.buildSessionProjection()` 先沿选定叶子的父指针取出记录。模型和思考级别取自这条路径。消息要再经过最近一次压缩选择保留区间，并应用区间内指向该记录的最后一次上下文编辑。返回值同时保留每条入选记录及其投影出的消息。

`named_leaf_private` 证明两份索引只要在已选叶子及沿途查找的祖先上相同，即使文件最后一条记录不同，整个投影也相同。`append_siblings_private` 将结论落实到追加的会话记录。新增记录的 ID 不能覆盖祖先查找所依赖的键，其编辑目标可以指向祖先。父记录的序号严格早于子记录时，`named_restore_finishes` 给出足以得到实际结果的遍历界限。显式空叶子得到空上下文。指定的 ID 没找到时，Pi 回退到文件最后一条记录，此时追加记录可能改变恢复结果。[Lean 定理](PiContextProjection.lean)

三个保留与编辑条件从固定 TypeScript 语法树提取，经 LemmaScript 翻译。索引遍历、压缩选择、编辑与投影组合在 Lean 中手工翻译。时间戳到毫秒的转换作为相同的宿主函数传入。99 次离线对照调用原版 SessionManager 的索引、上下文和投影方法，与 Lean 比较完整可序列化投影，覆盖旁支编辑、连续两次压缩、缺失的保留起点、空与未知叶子等。范围是本地会话数据的内存重建，文件访问权限、掉电后的存储持久性和之后的提供商请求转换各有独立边界。[源码差分](pi-context-compare.cjs)

### Pi 从磁盘恢复会话（D3、O3）

`recover_from_surviving_lines` 从解码后的文件字符开始，允许一次读取跨行、一个字符块只包含一行的一部分，也允许完整行之间夹有无法解析的行。对有效的当前格式文件，如果最后还有一段无法解析的内容，重开所得的上下文等于仅用此前被接收的记录、按原顺序重建的上下文。这里的上下文包含消息、来源记录、模型与思考级别。索引重建默认选中最后一条非头记录。父指针向更早的记录移动时，`reopened_finishes` 给出取得实际上下文的遍历界限。

没有末尾换行时，`complete_tail` 说明最后已解析的记录仍会被接收。若有效文件需要补换行，再读一次会得到同样的记录。没有有效首条会话头的非空文件在会话初始化前被拒绝。这些性质描述成功的读写调用。发生掉电时最终留下哪些字节由文件系统决定。[读取、修复、迁移与恢复定理](PiDiskRecovery.lean)

四个文件头与版本判断由 LemmaScript 从固定源码生成。按字符分行、迁移和索引到上下文的组合由 Lean 描述，UTF-8 解码和 JavaScript 单行 JSON 解析是宿主边界。通用定理参数化接收单行的函数，差分样本另用 Lean JSON 解析器独立计算实际结果。投影结论限于有类型的会话记录和整数版本号。旧格式迁移以实际抽取的 UUID 序列为输入。v1 转换按原顺序更新同一个数组，v2 将旧消息角色改为 `custom`。在 22 种文件状态下，用原始读取长度、每次最多 1 或 7 字节分别运行固定源码。82 项 Lean 对照覆盖接收的记录、补换行、重写和恢复的完整投影；另以超过 1 MiB 的文件走过真实头部扫描回退。[磁盘差分检查](pi-disk-compare.cjs)

### Pi 双感叹号命令的上下文排除（D2）

Pi 的 `!!` 入口把排除标记传给 Bash 结果记录器。空闲时立即追加，流式回复期间先排队。记录包括命令、输出和截断信息。`recorded_hidden` 检查记录器写入的角色与排除标记。模型转换会丢弃这条记录，压缩估算给它计零个 token，但它在选择切点时仍有消息位置，也能作为一轮的起点。

`selected_model_input_private` 与 `selected_path_private` 从同一已选路径上的两份原始记录开始。公开记录相同，私有 Bash 记录的位置和 ID 保持不变，其命令、输出、退出码、截断路径、错误及时间戳都可变化。两份历史经过检查点保留和编辑后，普通模型输入相同。对任意非负保留预算，是否生成压缩准备、首个保留 ID、分割标志、送给历史摘要和轮前缀摘要的两个消息数组也相同。定理覆盖生产入口使用的 `findProjectedCutPoint`，包括被省略的助手消息和目标位于后缀以外的编辑。范围是模型与摘要输入，本地文件和界面仍可显示原文。[Lean 定理](PiContextSecrecy.lean)

记录字段和文本模板从源码抽取。角色、切点、预算比较和恢复后缀的判断使用 LemmaScript。有序扫描和编辑后的消息选择在 Lean 中手工建模。JSON 序列化的 UTF-16 长度作为宿主函数传入，普通文本的 UTF-16 长度单独计算。13 份会话历史生成 356 项 Lean 对照，覆盖即时和延迟记录、公开命令、检查点、编辑、摘要及 130 组切点窗口。另有 12 项源码对照检查 SDK 转换和摘要请求构造，包括取消排除后公开输出能被观察到的情况。所有检查均离线运行。[源码抽取](extract-pi-context-secrecy.cjs) · [差分检查](pi-secrecy-compare.cjs)

### Pi 自动压缩判断与用量来源（D2）

`selected_usage_private` 从已选路径上的原始记录开始，只替换同一位置、同一 ID 的私有 Bash 消息。经过检查点保留、上下文编辑和消息投影，估计总量、采信的提供商用量、后续估算量以及用量的消息位置都相同。提供商用量取自最近一条有正用量且未以错误或中止结束的助手消息。Pi 将这条消息映射回源条目，并检查它在原分支中是否晚于最后一次编辑或压缩。如果分支末尾追加其中任一记录，`last_change_recounts` 证明旧用量一定失效，Pi 会合并系统消息、应用工具声明变更，再计入普通消息。

发请求前，只有物理模型窗口为正、已启用压缩且估计量严格大于窗口减预留量时，才通过阈值检查。虚拟模型把同一项检查推迟到路由选出物理模型以后。`located_after_private` 进一步覆盖助手回复之后的决策。固定回复、模型、设置、重试状态及对应对象的身份关系后，私有输出的改变不会影响执行哪一步，包括跳过、按阈值压缩、溢出后压缩、先省略再压缩重试，以及报告重试次数已用尽。运行时消息也允许在对应位置替换排除记录。定理止于调用压缩或报告失败的边界。[触发定理](PiCompactionTrigger.lean)

版本固定的 AST 经 LemmaScript 翻译用量计算、有效性、阈值和溢出判断的组合条件。有序遍历、系统消息合并、对象身份查找及控制流在 Lean 中建模。时间解码、JSON 序列化长度、提供商错误文本匹配和路由所得的物理模型作为外部输入，数字限于类型正确且在 JavaScript 安全整数范围内的 token 及其运算结果。539 项离线 Lean 对照取自 15 份路径，包含 187 次回复后的判断，也调用了普通模型和虚拟模型的真实请求入口。压缩执行器记录调用参数，无网络请求。[源码抽取](extract-pi-trigger.cjs) · [差分检查](pi-trigger-compare.cjs)

### Pi 压缩时发出的摘要请求（D2）

Pi 按转换前的消息条数决定要不要分别请求历史摘要和本轮前缀摘要，再从摘要正文中过滤标为私有的 Bash 记录。因此，历史部分即使只含私有消息，在分轮时仍可能发一次历史摘要请求。定理比较在原位替换这些记录的两次执行，保留记录的 ID、条数与公开历史。

`selected_requests_private` 从所选会话路径推到模型调用接口。给定相同的调用配置、时钟、会话 ID 生成序列以及针对请求的响应和回调行为，两次执行发出的每个请求都相同，包括阶段、模型、系统提示、用户正文和选项，发生重试时也保持顺序及次数。`attempts_bounded` 证明每个进入的阶段至少发送一次，最多发送重试预算加一次。`no_prefix_after_rejection` 证明历史摘要被拒绝后，后面的阶段不会发出请求。若历史摘要以长度上限结束，`length_stops_split` 进一步给出完整序列，其中只有一次历史请求。[Lean 定理](PiSummaryRequest.lean)

七个纯判断或常量从固定源码抽取并经 LemmaScript 翻译，提示词和文本模板直接取自 TypeScript 语法树。有序分派、文本拼接、UTF-16 截断和重试循环在 Lean 中建模。工具参数的 JavaScript 枚举顺序与字符串化、错误是否可重试、时钟及新 ID 都是宿主输入。范围截至流式或普通模型调用接口，字符串限于可用 Unicode 标量表示的输入。61 项差分检查运行固定版 Pi 的准备、摘要和重试代码。58 次压缩流程中，本地替身捕获了 57 次完整调用，包括拒绝、回调异常、退避中止和重试耗尽。[源码抽取](extract-pi-summary.cjs) · [差分检查](pi-summary-compare.cjs)

### Pi 压缩检查点的写入、回滚与冷读（D3、O2）

`checkpoint_branch_local` 从会话的条目索引和选定叶子重建系统消息，并将父 ID、摘要、保留起点、用量、详情和时间写进检查点。只要当前叶子仍在索引中、它与可达祖先在两份历史中一致，并固定本次参数，改写其他分支不会改变检查点。源码中空的保留 ID 和缺省的保留 ID 有不同含义，模型保留这一差异。

`last_checkpoint_on_disk` 覆盖处于逐条追加阶段的会话。对任意此前成功写入的序列，如果父指针沿有限秩下降，模型能从当前叶子构造出完整检查点。成功追加后，能在内存索引和文件的最后一行找到同一条记录。`completed_reopen` 将整个写序列接到 JSONL 冷读和上下文重建，条件是写入前已写出的文件与内存一致、文件内容保留、文件头有效且逐行编解码保真。首次出现用户或助手消息时，之前暂存的记录也会写出。[写入及恢复定理](PiSessionWrite.lean)

若持久化抛错且新 ID 此前未被占用，`failure_restores` 证明内存行、索引、叶子和首次写入标志都回到原值。文件系统抛错前可能已经接收部分字节。定理对这种文件只使用实际读回的数据，不承诺掉电持久性。文件写入条件复用 LemmaScript 生成的判断，检查点字段由固定 TypeScript 对象的 AST 直接生成，追加、回滚与读回的组合在 Lean 中建模。[字段抽取](extract-pi-write.cjs)

125 项差分检查经过 27 次追加，使用真实临时文件。执行了延迟建档、空叶子、切回旧分支、关闭持久化、无文件路径以及连续压缩。五个文件操作分别注入异常，观察内存回滚；12 次成功冷读同时比较完整记录和重建的上下文。[源码差分](pi-write-compare.cjs)

### Pi 压缩成功后的两种通知（O1、O3）

手动压缩和自动压缩都会在写入后读取整份会话的非头记录。扩展通知 `session_compact` 引用其中最早一条类型为检查点且摘要文本相同的记录。`reports_new_iff` 给出了归属本次追加的充要条件。只要新记录此前不存在，就需要此前所有检查点的摘要均与本次不同。这一条件也涉及当前分支以外的记录。

`published_events` 从当前叶子构造检查点，组合内存追加、查找、刷新后的消息投影和 token 估算，给出成功路径发出的两个完整 JSON 对象。通知按追加后、刷新前取得的条目列表选择。随后 `compaction_end` 携带本次摘要、保留起点、压缩前 token 数、用量、详情和刷新后估算值。两次读可以对应不同叶子。范围截至对事件发送函数的调用，假设所选行的字段在读取期间稳定、刷新和相关回调正常返回。JSON 比较使用可序列化字段。[归属和结束事件定理](PiCheckpointEvent.lean)

两个入口的类型及文本匹配条件经核对后由 LemmaScript 翻译，通知、结果与结束事件的字段从各自入口的源码对象生成。24 次离线差分调用执行固定版手动及自动入口、会话追加和 token 估算，逐个比较 48 个完整事件。摘要生成器给出固定结果，检查覆盖普通历史、已有不同摘要的历史、空摘要、刷新后保留或切换叶子以及重试标志。重复摘要时的归属结论由列表定理给出。[源码抽取](extract-pi-checkpoint-event.cjs) · [差分检查](pi-checkpoint-event-compare.cjs)

### Pi 压缩失败能证明什么（O2、O3）

`failure_events_insufficient` 证明，在同一种压缩入口、相同错误消息与取消状态下，仅凭失败事件无法判断检查点追加是否已成功返回。摘要生成时报错和写完后刷新上下文时报错，可以产生完全相同的事件序列。对原已进入逐条追加且文件与内存一致的会话，前者保留原有行，后者多了一行检查点。`failed_after_checkpoint` 从此前的成功追加、当前叶子和父指针重建这条记录，证明读取新条目、刷新上下文或估算 token 时报错，文件末行和内存索引仍保留它。比较期间会话文件和索引没有被其他写入者替换，成功写入的内容仍然保留。[失败报告和文件状态定理](PiCompactionFailure.lean)

手动压缩先报告开始再进行准备，自动压缩在准备返回之后才报告开始。因此准备抛错时，自动入口不会发压缩失败事件。若文件操作本身抛错且新 ID 原来空闲，可证明内存回滚；最终的文件字节需要独立读取。若取消标志成立，两种失败事件都省略错误消息。定理涵盖默认摘要路径从准备到写后估算的异常，以及异常处理正常返回到调用方之前的事件发送。监听器自身的后续行为、错误处理再次抛错和断电留存的字节各有独立边界。

两个调用方的执行顺序、开始标记、失败事件字段和错误前缀从固定源码的 AST 提取，取消判断经 LemmaScript 翻译。回调在哪一步抛错、进入 catch 后归一化的错误文本和文件系统是否成功是外部输入。45 次离线运行执行原版手动、阈值或溢出入口，以临时 JSONL 文件核对 135 项观察，同时检查内存、文件证据和事件。21 次在追加成功后才失败，合计记录了 63 个失败事件。[源码抽取](extract-pi-compaction-failure.cjs) · [差分检查](pi-compaction-failure-compare.cjs)

### DSH 原始信号、包装层信号与工具准入（P1）

`DispatchSignals.lean` 对固定版本的 `fuseToolSignals` 与 `dispatchToolBody` 作手工控制流建模。`native_entry_iff` 把原有审批定理的 `abortedAtBody` 展开为原始信号与包装层信号的状态。两个独立信号都已取消时，源码先取包装层的原因；执行中收到取消时，则保留先送达的原因。`before_dispatch_iff`、`pending_has_no_result`、`normal_return_cancelled_iff` 分别描述已解析工具在调用前取消、执行中尚未返回、正常返回时的结果。模型以 JavaScript 标准取消信号的状态和事件顺序为输入。

差分检查实际执行固定源码的准备、审批、分派、信号合并和工具体调用方法，以内存工具和可控 Promise 观测。58 次调用包含直接允许、拒绝、询问后允许或拒绝、包装层短路、复用或替换信号及取消顺序，共生成 168 项 Lean 对照。覆盖范围止于一次原生委托，工具抛错、外部取消源实现以及结束后包装层改写结果需另行分析。

### DSH 工具异常从分派到最终观测（P1、O3）

`DispatchReport.lean` 连接原生和外层两处异常归类、包装层返回值的取消处理与 `ToolCompletion.complete`。`extract-dispatch-report.cjs` 从固定 TypeScript AST 提取识别条件、两处捕获条件、取消码选择及成功结果替换条件，经 LemmaScript 生成 Lean。模型手写组合分派与完成步骤；JavaScript 对象身份、属性读取、消息渲染、输出规范化和原生事件顺序作为相应边界的输入。外层可以丢弃原生结果。完成阶段仍可能遇到后置策略拒绝或最终内容处理失败。

`outer_cancel_from_admission` 将一次原生工具准入的审批条件接到外层取消错误的最终身份；它以到达外层捕获、识别为调用方取消及最终内容处理成功为前提。`neutral_failure_hides_entry` 证明同一无法识别为取消的外层错误，即使工具启动情况不同，也可以产生同一份最终记录。差分检查运行固定源码的 `dispatch`、`complete`、`finish` 和 `notifyResult`，观测实际工具入口、是否经过后置策略、分派结果、返回对象及观察者收到的对象。56 次内存调用共检查 168 项 Lean 观测，覆盖取消先后、独立包装层信号、原生或外层抛错、包装层主动返回、后置拒绝及最终内容处理抛错。

### DSH 结果对象的调用归属（O1、O3）

`ResultOwner.lean` 用不透明的对象和令牌编号表示 JavaScript 的引用相等，用最近一次写入描述单个管线实例的 WeakMap。源码提取器检查令牌创建、分支顺序、复制的字段、输出契约调用与登记顺序，并用 LemmaScript 翻译复用、错误复制和重新校验三个分支的选择。输出契约建模为当前工具对候选 JSON 值的检查和呈现，结果可成功或抛错。输入范围是身份稳定、字段可正常读取的结果及未更换的执行令牌。

`latest_mark_iff` 允许中间穿插任意次对其他对象的登记。`repeat_reuses_result` 证明一次成功归一化所交回的对象可以在同一次调用再次复用。`foreign_presentation_independent` 将跨调用成功结果的重新校验接到已有的完成定理：旧值和额外上下文固定时，旧展示字段对最终报告无影响。`rejected_value_skips_post` 刻画当前契约拒绝时的最终错误路径。错误结果的包装层展示、主动附带的上下文，均不在成功展示的独立性结论中。

差分检查使用固定源码连续创建具有相同公开 ID 的执行实例，走实际 WeakMap 读写、分派、契约校验、完成及结果通知。40 次调用包含原对象、另一实例的对象、两种实例下的按值复制和新包装层结果，覆盖查找失败、契约拒绝、额外上下文和取消。192 项观测核对分支、登记顺序及返回身份、分派结果、最终通知，以及成功归一化后再次交回同一对象的分支。

### DSH 从结果通知到会话内的审计记录（O1、O2、D2）

`ResultJournal.lean` 将结果归一化、完成、通知与模型顺序的批次槽位连接起来。源码提取器检查 `finish` 返回的对象、分发和回调的参数顺序，直接从固定 TypeScript AST 生成消息字段、会话结果字段和批次跳过时的合成结果。沿用已有 LemmaScript 槽位模型得到追加顺序及来源引用；异步调度、回调反应和由消息构造器领取的 UUID 作为模型输入。适用范围为字段符合 DSH 类型约定并可物化的结果。

`completed_slot_evidence` 从已准备槽位和当前提交游标推出追加的结果正文、指向同一槽位的调用记录以及各观察者所见。`synthetic_receipt_without_delivery` 描述批次取消跳过余下调用时的另一条路径。`success_value_not_recorded` 只涉及一条结果记录的字段；成功值若出现在渲染内容或元数据中，这些字段仍会被记录。`foreign_success_both_channels` 将跨调用旧展示字段对最终结果的独立性推广到实时通知和会话记录。

差分检查在同一内存 Session 运行两批共用公开 ID 的单调用，控制两种完成顺序，穿插无关会话事件。实际执行管线、批次调度器及 Session 的 append，检查回调和批次调用方所收对象的引用身份、完整结果事件正文及来源序号。内存与文件用例共 44 批，产生 120 次回调投递、36 条结果记录和 160 项 Lean 观测，包含普通成功、具名工具错误、后置阻止、无日志、追加前失败和取消跳过。

### DSH 启动前的持久意图和结果回读（O1、O2）

`ResultReadback.lean` 从已准备的槽位确定调用事件的位置和最终结果，通过结果事件实际携带的 `sourceEventSeqs` 接回该调用。消息 ID、时间和 turn/step 取自对应的构造边界；会话事件字段由固定源码 AST 生成。定理复用已有 LemmaScript 槽位、写入回执和冷读模型，比较冷读后的整条调用与结果事件。模型在序列化前擦除进程内的执行对象和槽位标识。`pre_body_call_receipt` 证明顶层工具检查点通过时，这次发布的调用记录已由参与刷新的写入器完成文件同步；首次建档还需链接文件并同步会话目录。

`completed_slot_readback` 要求发布结果前写入器的已确认与待写前缀合起来与会话一致，且随后覆盖结果的刷新成功。调用和结果可分属不同写入批次，其间允许其他事件。结论适用于同一完整制品、会话标识与路径检查通过、逐批编解码保真并通过 V4 关系校验的冷读。`synthetic_pair_readback` 对被跳过的槽位给出合成调用及取消结果的读回位置。

文件用例通过默认跟踪器注册写句柄，使用真实 SessionStore、工具检查点、POSIX 写入和同步；每次回读新建 reader，另以 Session.fromRestore 核对文件前缀。普通 JSONL 与 zstd 各运行同样的 10 批。在上一次调用结束后，模型用相同公开 ID 声明下一次调用。16 次带日志的真实工具体在入口核对了检查点磁盘快照；另有 30 次显式刷新并冷读、26 对调用和结果位置的核对，共 68 项新增 Lean 观测。测试使用单进程临时文件、无竞争租约，并控制后台定时器以确定落盘时点。

### DSH 如何报告中断工具的状态（O1、O2）

`RecoveryClaim.lean` 从文件事件重放固定版本的恢复模型。`latest_advertised_lifetime` 允许任意历史前缀，也允许多个工具交错。在本次声明仍待处理的区间内，恢复结果的错误码、提示文字和来源引用由最近一次同 ID 启动记录决定。重新声明会清除旧启动记录。无相应启动记录时恢复结果使用 `TOOL_NOT_STARTED`，其含义限于 DSH 所见的记录。有启动记录时使用 `TOOL_OUTCOME_UNKNOWN`，提示先核实可能存在的外部副作用。`unknown_points_to_file_row` 在序号与物理记录下标一致的前提下，把引用定位到文件中对应 ID 的具体启动行。

差分测试在普通 JSONL 和 zstd 文件上分别取样。固定 DSH 的 `interruptedTurnClosers` 与 Lean 分别读取相同的冷读前缀，比较完整提示内容、错误码、调用 ID 和来源引用。共 48 个前缀，包含 18 个仅登记、12 个已记录启动但缺结果、18 个恢复时无需补工具结果的状态。测试覆盖先完成一次再复用公开 ID，以及结果追加前失败。测试在可控的落盘边界调用恢复程序，未注入操作系统崩溃。

### DSH 再次恢复同一份完整会话（O1、O3）

`ResumeStability.lean` 复用已有的恢复程序、会话准备模型和按调用 ID 重放的定理。`prepared_history` 从会话准备成功推出返回的完整事件序列，包括日志中原有的事件、补写的恢复记录和构造器按需追加的标记。`restored_claims` 从原文件末尾的位置向后读取恢复结果，给出仍待处理的调用应有的错误码、提示正文和引用。若将第一次成功恢复的完整序列原样交给下一次恢复，`repeated_resume` 推出无需补写恢复记录或标记；`reopened_agent_history` 推出再次准备成功时返回相同的全部事件，允许两次时钟不同。提取器还检查修复批次和构造器后缀的两处追加条件经 AST 投影得到同一个 LemmaScript 函数。重复恢复时该函数在两处均返回假。成功发布第二个会话时，观察者所见为相同的恢复前缀加上自本次准备后新增的事件。

差分程序在每个冷读点复制会话文件，用独立的会话存储和写入跟踪器在副本上顺序执行两次固定源码的 `AgentLoop.resume`。两次都通过 JSONL 写句柄和会话准备、发布、释放路径，在同步的 `session/created` 回调中核对会话对象和事件，并用新的文件读取器核对完整历史。每次第二次恢复还核对持久化批次调用次数和原始文件字节。普通 JSONL、zstd 各有 24 个文件前缀，共 96 次恢复。测试使用单进程、指定文件路径和模拟的无竞争租约，保留真实的恢复、批次追加、POSIX 同步及重新读取。Lean 的稳定性前提是同一份完整历史，两次之间追加了新业务事件时需要按新历史计算。

### Pi 从会话文件恢复工具执行权限（P1、P3、D3）

`PiRestoreTools.lean` 接续文件扫描、父链遍历、工具声明重放和模型执行入口。没有系统消息时保留原活动工具，并清空上一次恢复的待注册名称。有系统消息时，表中按顺序先删除再添加，各工具按最终声明决定是否保留。尚未注册的名称可以进入待注册集合，当前注册表才提供可执行定义。非内置工具只有从未被提及且按注册规则自动启用时，才因新注册被加入。用户提供的工具修饰符在最后按顺序生效。默认启动走恢复；显式指定普通工具列表或设置 noTools 时跳过这一步，维持构建运行环境时选定的工具。

`disk_execution_source` 将模型工具入口追溯到实际读取的文件记录及所选叶子的父链。`removed_tool_cannot_enter` 证明，对已删除的工具，后续没有同名变更且未显式加回时，正常的新工具注册规则也不能使它重新进入模型调用入口。仅改变旁支，或在当前分支插入任意非系统消息时，对活动、待注册、已恢复三组名称的结论均保持。该结论适用于普通字符串工具名和可终止的父链，信任系统记录与宿主配置，调用期间注册表及钩子的约束沿用 PiInvocation。经另一工具发起的嵌套调用有单独的可调用规则。

提取器检查固定 TypeScript 的恢复、SDK 启动选择和设置修饰符代码。三个布尔决策交由 LemmaScript 翻译，集合更新和分支顺序用 Lean 表达。差分测试实际打开 5 份 JSONL，通过 Pi 的恢复与运行时工具选择代码运行 60 组恢复、240 次模型工具调用尝试，另核对 16 组构造器启动。321 项观测比较读回的事件、活动和待注册的名称、恢复名称及进入工具体的定义标识。工具体仅记录入口；构造器用测试提供的工具注册表替代 provider 初始化。

### Pi 的待启用工具和内置工具搜索（P1、P3、O3）

`PiPendingTools.lean` 从一次恢复结束开始跟踪名称。模型区分显式工具选择、准备请求时的列表更新、注册表刷新和新一轮执行到达的清空点。一次刷新可以继承活动名称、采用显式名单、自动发现符合条件的定义或使用恢复留下的待启用项。最后选中的实现必须通过刷新后的注册与激活规则。对任意上述操作序列，`pending_history` 给出一个名称继续待启用的充要条件。`file_delayed_entry` 在排除本次刷新的其他启用来源时，把实际入口追溯到会话文件中当前叶子的祖先记录，并证明这项待启用状态连续存在。下一次恢复或 reload 可以重新建立待启用集合，构成新一段历史。

`PiToolSearchAuthority.lean` 连接原装搜索工具的候选过滤、排序结果、加载报告和新的模型工具列表。权限结论对任意评分筛选和任意保留名称的排序都成立。源码提取检查候选名称经过文档构造、索引、评分、排序和截取时的传递。BM25 分数和数值排序由实际 TypeScript 提供，Lean 证明返回名称的来源与允许启用的范围。工具搜索注册时默认不激活；定理涉及该工具已注册并得到调用的场景。

差分从同一批真实临时 JSONL 文件恢复。17 段操作历史覆盖新增、替换、显式撤销、启动前后失败、独立自动启用及过滤。64 次状态对照、34 次后续调用和 17 次分支读取检查合计 115 项 Lean 观测。另运行 8 次原装搜索，比较候选、截断后的名称、活动与待启用集合，并通过真实调度器发起 48 次模型工具调用、96 次搜索前后的嵌套调用，共 176 项 Lean 观测。测试工具体记录入口和定义身份，运行开始测试在调用模型的位置使用本地回调。原装搜索使用扁平参数 schema。


`search_cannot_grant_nested_entry` 证明注册表、参数校验及权限钩子结果相同时，原装搜索不能为嵌套调用新增执行权限。搜索只会加载 `deferred` 或 `codemode` 工具，注册后它们已可供嵌套调用。`direct` 工具需要先启用，搜索不会新启用它。若原先启用的直接工具仍符合当前策略，`search_preserves_nested_tools` 和 `search_preserves_nested_entry` 进一步证明整个有序列表和具体调用的入口结果保持相同。

### Pi 排队中的嵌套调用绑定到哪份工具定义（P1、P3、O1）

固定源码先发出开始事件，然后根据父调用是否持有队列、会话的串行设置和此时工具的执行模式，决定是否等待。LemmaScript 从 TypeScript AST 转换这项判断、子调用的队列持有标记和缺失助手消息的拒绝条件。宿主开始派发时重新读取可调用工具，并在权限钩子之前选中工具、转换参数和校验 schema。提取器核对这两次读取的位置，以及从参数校验到工具体的对象传递。[源码提取](extract-pi-invocation.cjs)

`history_entry_iff` 给出工具体实际进入的充要条件。模型允许开始事件期间、实际排队期间和选中工具之后出现任意有限段会话操作，包括刷新注册表、改变活动工具或启动会话运行。该次调用使用派发时注册且可调用的实现。若等待钩子时同名工具被替换或停用，当前调用仍需通过取消、拒绝和上下文检查，随后使用已捕获的实现和已校验的参数对象。`next_binding` 把后续新调用接到变化之后的注册表。钩子的返回值和取消信号是定理输入，参数对象的字段可被回调修改。定理以派发和钩子已取得相应结果为前提。[队列和执行定理](PiQueuedEntry.lean)

`issued_entry_origin` 把进入工具体的调用 ID 和定义接到父调用签发的那次开始事件，给出记录器、名称和原始参数序列化值。对应 JavaScript 调用 ID 时要求父作用域的计数可被 Number 精确表示。开始事件进入逻辑历史后，实际记录器仍有条数和字节上限，超限行为见已有的记录器定理。[记录归属](PiNestedReceipt.lean)

源码差分覆盖 3 组开始事件回调期间的变更、6 组排队后和钩子期间的两阶段变更、16 组父子调用与助手消息的组合。72 项 Lean 观测核对队列持有、实际定义、参数、后续调用和记录。工具体使用本地回调，排队、校验、权限回调和记录器走固定版本的源码。[差分程序](pi-queued-entry-compare.cjs)

### Pi 的调用前钩子如何决定能否进入工具体（P1）

Pi 先检查是否注册了 `tool_call` 回调。存在回调时，扩展 runner 创建上下文，按扩展顺序复制各自的处理函数列表，逐个等待回调。回调能修改已校验参数对象的字段。执行期间新增或取消注册会改变下次调用的名单，这次继续使用快照。`first_stop` 证明第一个抛错或被 runner 读为阻止的回调终止分发，给出已调用的有序前缀。`full_snapshot` 刻画所有回调正常继续时最终返回的对象，包括最后几个回调没有返回值的情况。[分发定理](PiToolPolicy.lean)

调度器等待钩子后再次检查取消状态，并读取返回对象的 `block` 属性。`veto_stops_body` 从快照中的具体回调一直证明到工具体入口，显式要求调度器读取该对象时拒绝仍然有效。`exception_stops_body` 证明回调抛错关闭串行、并行和嵌套执行入口。`policy_entry_iff` 将分发结果接到已有的排队、注册表、参数校验和上下文条件。模型对回调的返回、异常和状态修改作量化。LemmaScript 翻译回调处理结果的三个控制流分支。跨 await 的名单快照、结果对象和堆状态用 Lean 建模。入口充要条件以最终属性读取正常完成为前提。[源码提取](extract-pi-tool-policy.cjs)

固定版本的内置工厂入口中，直接注册 `tool_call` 的是 MCP。这个回调负责等待相关服务器就绪。正常返回值为 undefined，等待或前置操作抛出的异常沿钩子传回。`stock_only_dispatch` 描述仅挂载该回调的调用。用户安装的扩展、运行期间间接注册的回调均可改变名单。[内置注册与就绪定理](PiToolPolicy.lean)

差分运行固定版本的注册与取消注册、处理函数快照、会话钩子和三种调度入口。23 次调度调用覆盖空名单、多个扩展、执行期间取消注册、结果顺序、异常、参数对象和取消。另有 6 组原装 MCP 回调与等待函数对照，使用本地就绪对象，并将同一回调挂到实际嵌套调用。共 127 项 Lean 观测。[差分程序](pi-tool-policy-compare.cjs)

### DSH 和 Pi 权限分支的翻译验证

同一份固定源码现在有两条读取路径。原有提取器生成 TypeScript 权限投影，LemmaScript 将它翻译成证明使用的纯函数。独立提取器直接读取 DSH 和 Pi 的原始 AST，将所选分支中的短路、取反、条件选择和提前返回写成 Lean 语法树。它检查具体的读取位置、返回标签，以及构造结果正文时省略的语句。第二条路径不读取第一条路径生成的程序。[独立提取器](extract-permission-branches.cjs)

`compile_correct` 对这门分支语言中的所有程序证明，从语法树转换到判定树会保留返回值、异常读取和最终状态。一次读取可以改变状态，也可以失败。把访问顺序记入状态，定理同样保留这份记录。`successful_reads` 给出到达指定返回值的读取路径。[分支语义与编译证明](BranchSemantics.lean)

对 DSH，证明从 `prepare` 中选择审批或原决定的位置，接到审批结束后的取消、守卫和派发判断。对 Pi，证明覆盖权限钩子返回后的准备标签、嵌套队列是否需要等待，以及扩展回调是保留、替换还是立即返回结果。在读取正常且取值相同的条件下，各分支与既有 LemmaScript 函数对所有输入一致，包括任意 DSH 决策标签。两条拒绝定理直接以源码树给出的标签作为调度输入。`dsh_dispatch_reads` 和 `pi_prepared_reads` 还给出有状态读取时进入成功分支所必经的检查及其顺序。[对应定理](PermissionTranslation.lean)

对 DSH 原生回调，`dsh_prepared_native_entry_reads` 把同一次调用的准备和工具体入口接起来。拿到派发标签之后，中间件若调用原生回调，进入工具体还须依次查到该执行对象的取消状态、读取到未取消的融合信号、按当前上下文找到工具。中间件委托和执行对象的关联是这条组合定理的前提。真实方法的差分另核对查找参数、传给工具的参数和执行对象，以及调用前的 `bodyInvoked` 标记。信号融合、工具解析和工具自身由夹具提供。[原生入口定理](PermissionTranslation.lean)

差分运行固定版 DSH 的 `prepare` 和 `dispatchToolBody`、Pi 的 `prepareToolCall` 和 `emitToolCall`，队列部分运行原方法中的完整判定表达式。178 个案例产生 368 项 Lean 观测，包括读操作报错、短路跳过、两次取消检查取得不同值，以及审批返回对象的归属。这里把 JavaScript 的具体属性访问和外部调用作为观测，把工具结果正文的构造与决策标签分开。原始 AST 的解析、观测点选取和省略字段仍属于可信部分。[源码差分](permission-branch-compare.cjs)

批调度的 `startCall` 取出 `prepared.exec`，`dispatch` 的内层闭包捕获该对象，再作为第二个实参传给 `tool.execute`。提取器沿局部绑定和调用实参追踪这个引用，生成 TypeScript 投影并交由 LemmaScript 翻译。`scheduled_entry_iff` 从一次就绪调用的审批结果开始，给出工具体收到指定对象及检查记录的充要条件：准备分支允许派发、调度器可继续、所选 Cordis 监听器链到达原内层回调、原生入口检查成功。`scheduled_entry_evidence` 进一步推出对象身份相同、该链只到达内层一次，以及同一对象的检查顺序。这里允许监听器修改对象字段；对象引用用外部标签表示。适用条件是事件解析保留原内层回调，原装终端的事件观察器对该事件直接返回。[组合证明](PermissionTranslation.lean) · [引用传递提取器](extract-waterfall.cjs)

另用真实的批调度、准备、Cordis、派发及原生入口方法运行了 36 个双调用批次。两次调用使用相同的公开参数，夹具为执行对象单独分配身份，并让外层监听器等待第二次调用开始准备。依次组合正常进入、审批拒绝、守卫拒绝、监听器截停、取消、工具缺失六种状态，核对每个槽位实际进入的工具体、对象身份和成功路径读取记录。双调用部分新增 72 项对照。此外，`stock_entry_iff` 将顶层有 agent 的原装超时、会话检查点监听器代入同一条准入定理：工具查询正常、有时限时 deadline 创建成功、会话刷新成功且检查点未观察到取消，才可能到达原生入口。按两种监听器顺序使用真实处理器再运行 18 个场景。本组 `PermissionBranchObservations` 共 458 项。内存工具、信号融合、时限、会话刷新与工具查找由夹具提供。[双调用源码对照](scheduled-native-fixture.cjs)

### DSH 的审批请求与工具实参

审批服务收到的 `toolName`、`agent`、`callId` 和 `signal` 各自取自就绪执行对象。原生入口稍后用名称、agent、是否有父调用以及 toolSet 查找工具，把本地保存的参数作为第一个实参交给 `tool.execute`。同一个 AST 提取器还读取了超时监听器与原生入口对 `signal` 的写入目标，以及会话检查点监听器到 `next()` 之前的语句。经 LemmaScript 翻译后，`stock_preserves_use` 证明这两层监听器和原生入口的直接字段写入保留查找条件和参数。底层调用与其他代码对执行字段或其所指对象的改动属于环境效应。[源码字段投影](extract-stock-fields.cjs) · [字段与准入证明](StockToolFields.lean)

`admitted_payload_iff` 把字段读数接到同一次执行的调度、监听器和原生入口检查。对顶层有 agent 的调用，必须完成会话刷新且检查点未观察到取消。嵌套或无 agent 的调用跳过该检查点，仍需通过原生入口。模型允许在审批取值和进入包装器之间显式记录外部字段写入。`matches_after_edits_iff` 给出工具用途保持一致的精确条件，包括名称、agent、工具集、参数以及父调用的有无。`latest_field_write` 可追溯每个键最后一次赋值或删除。这里的参数从成功获得的快照起算，工具集和 agent 均以对象身份比较；工具内部解析资源、同一工具集内部的注册变化和外部回调的原地修改需单独处理。

固定其余身份和展示信息，两次审批即使在成功执行的默认路径上交付了不同参数，Host 请求、Web 请求和 asked 记录也可以完全相同。`no_transcript_decoder_for_delivered_arguments` 证明无法仅用这三份记录还原一般调用实际交付的完整参数。有些工具的展示理由可含有参数的部分信息，这条定理固定了理由。[已交付参数的定理](StockToolFields.lean)

源码对照运行实际的参数快照、冻结、审批请求构造、原装超时与检查点处理器、融合信号、工具查找与调用。96 个内存场景覆盖两种监听器顺序、有无超时、有无工具集、三种调用范围和四组 JSON 参数。顶层与无 agent 的调用经过批调度，嵌套调用直接进入准备和派发。原生信号、对象身份和给工具的实参均取自运行时。8 对普通读取还在同一 agent 和信号上核对了相同的结构化审批字段和不同的交付参数。新增 560 项 Lean 对照，权限分支组累计 1,018 项。[字段对照](stock-tool-fields-compare.cjs)

### DSH 等待审批期间的参数快照

固定版本的 `createExecution` 在调用可扩展的审批策略前用 `snapshotJsonValue` 复制参数；成功时对复制结果执行 `deepFreeze` 并放入就绪对象的 `arguments` 字段。复制器每次遇到数组或记录都分配一个空容器，再写入子值。两个字段即使引用同一个原对象，遍历完第一个字段后，第二个字段也会重新分配。若再次遇到仍在当前祖先栈里的对象，复制器拒绝这次输入。[固定源码](../../upstream/packages/util/values/src/index.ts) · [关键语句提取](extract-snapshot.cjs)

LemmaScript 翻译了容器类别、根槽位、活动祖先、无效数字和就绪字段的选择。Lean 手写的状态转移记录父子槽位、分配地址和输入对象身份。`reachable_is_fresh` 证明成功快照的每条 JSON 自有字段路径所能到达的容器均与原对象分离。`original_writes_preserve_every_path` 允许调用方随后任意次改变原对象的键或子引用。`delivered_argument_isolated` 将这一结果接到真实调用对应的工具准入模型：执行对象的参数字段仍持有这次快照时，工具在任意路径读到的内容保持不变。[快照与工具交付定理](SnapshotIsolation.lean)

复制部分包含 85 个场景，比较了 588 次路径读取，生成 173 项 Lean 断言。在 42 个成功的复制样本上，还用固定源码中赋值和出栈位置的观测验证了完整事件顺序。两次集成运行在审批答复前修改调用方的原对象，再观察真实工具入口收到的参数。检查范围是成功复制后的隔离、被抽取的分支和这些对照；对象原型、属性描述符、代理和 getter 的宿主读数是输入。遇到有副作用的 getter，快照反映每次访问当时的值。此处沿用标准 JavaScript 新对象分配与普通数据属性语义。[源码差分](snapshot-compare.cjs)

### 已持有快照引用时的冻结保证

就绪对象的 `arguments` 赋值发生在 `deepFreeze` 返回之后。这个函数从根开始，遇到普通容器就登记对象身份、调用 `Object.freeze`，再把 `Object.keys` 返回的字段倒序压栈。属性任务出栈时才读取子值。重复身份被跳过，单独传给这个函数的活 `AbortSignal` 也会被跳过。[固定源码](../../upstream/packages/util/values/src/index.ts) · [冻结分支的源码提取](extract-snapshot.cjs)

复制证明现在同时给出每个新容器的种类以及自有数据字段的键。以标准 JavaScript 普通对象和数组的语义为前提，`freeze_terminates` 给出栈操作次数的上界：一次初始访问，再加上每个已分配容器的可枚举键数之和的两倍。`freeze_exactly_reachable` 证明冻结的容器恰好是从快照根出发沿自有 JSON 字段能到达的容器。证明允许 `Object.keys` 以任意顺序列出这些键。[遍历、终止和覆盖证明](SnapshotFreeze.lean)

`admitted_arguments_frozen` 把冻结连接到工具实参。即使另一个组件持有快照内部容器的引用，任意序列的普通属性赋值、增加、删除或数据属性重定义都保留工具读取的每条 JSON 字段路径。此结论使用 `Object.freeze` 对普通数据属性的标准效果；写失败时调用方如何处理异常不影响字段内容。替换整个执行对象上的 `arguments` 是另一处写入，仍需执行字段绑定的前提。[交付到工具体的定理](SnapshotFreeze.lean)

差分在 44 个成功快照上检查了真实冻结顺序、枚举键和最终值，再单独运行 6 个包含共享节点、环、不可达对象或活信号的图。测试通过保留的引用共尝试 489 次赋值、增加或删除属性，其中包含审批尚未答复时对嵌套对象的写入。冻结部分新增 144 项 Lean 断言，复制和冻结两部分合计 317 项。[冻结对照](freeze-compare.cjs) · [审批时间点与实参观测](snapshot-compare.cjs)

### DSH 怎样把一次审批答复用于工具派发

DSH 的审批服务先把答复转成固定的结果值，再由 `answer.then` 把结果交给等待审批的请求。有取消信号时，答复送达和取消共用同一个 Promise，先完成的一方决定结果。Lean 定理对任意有限的回调顺序成立。如果同一请求先收到 `allowed-once`，随后取消，再执行送达回调，请求取得的结果是 `cancelled`。答复送达后才取消时，审批结果保持允许，工具仍需通过派发前的取消检查。[回调与派发证明](ApprovalRace.lean)

`asked_dispatch_iff` 给出携带取消信号、进入原生 ask 路径的工具取得派发标签的充要条件，覆盖审批服务与 agent 是否可用、会话是否允许提问、两次审计追加是否成功、允许答复的送达顺序、工具守卫和最终取消检查。`dispatched_audit_pair` 给出同一审批 ID 的提问行和允许决定行。证明以会话追加调用成功返回为界。答复提供者的身份、磁盘掉电后的持久性和工具体的执行结果均需各自的证明。[审批日志](ApprovalLog.lean)

提取器读取固定版本的 TypeScript 审批分支、解决 Promise 的两个回调及错误码，由 LemmaScript 翻译结果判定。第一次完成决定 Promise 结果的规则用 Lean 单独建模。差分运行固定源码中的审批服务和工具准备方法，用同步观测点记录回调顺序，用内存会话记录审计行。38 个场景得到 242 项观测，覆盖取消先后顺序、无信号、策略拒绝、服务不可用和追加失败。共用的原生审批测试现在直接读取 DSH 导出的错误码。[源码提取](extract-approval-resolution.cjs) · [差分程序](approval-race-compare.cjs)

### DSH 的 Web 审批允许来自谁

原生审批服务把一次提问交给 Cordis 处理。Web 监听器比较调用上下文中的 Agent 与请求携带的 Agent。两者是同一对象时，它才向队列提交请求。网关接受客户端的结果后，`forwardWaterfall` 将其值交回服务。若最后一个接单客户端选择 `next`、队列已关闭，或调用没有作用域载体，监听器会执行下一位处理器。有载体但 Agent 不匹配时抛出异常。[分支提取](extract-web-approval.cjs)

`native_dispatch_iff` 针对下一位是原生末端处理器的情况。取得派发标签当且仅当监听器转发了同一 Agent 的请求、这次允许答复来自收到该事件的活跃 owner 连接、答复及时送达、同一次审批的提问与决定追加成功，而且策略、守卫及最终取消检查全部放行。对于安装额外处理器的情形，`dispatch_origin` 区分了 Web 授权与交给下游后得到的授权，并给出同一审批 ID 对应的两条审计记录。对已解码的 result 帧，`native_result_value` 还证明派发要求 value 正好是 JSON 字符串 `"allowed-once"`。结论以本次转发及被检查的回复为范围，peer 和 Agent 按对象身份比较。[来源与派发定理](WebApproval.lean)

差分串起固定源码注册的监听器、队列、转发 Promise、网关结果 RPC、审批服务与工具准备方法。39 个场景给出 117 项观测，覆盖正常结果、拒绝、取消时序、延续处理器、不匹配的作用域、关闭的队列及各种 JSON 值。连接和会话追加在内存中运行。网络认证、插件注册表的完整性和审计落盘各有独立边界。[差分程序](web-approval-compare.cjs)

### 从 DSH 启动配置到本次审批的监听器名单

固定源码中的 Web 模板依次应用 base 和 web-app 的配置。对审批涉及的五个包，最终 Web 配置中的三个根条目分别是原生审批服务、Host 的 Web 事件转发器和浏览器审批界面。浏览器界面订阅远程事件，两种角色之间由网关传递答复。ACP 与 SDK 配置分别声明各自的宿主处理器。检查用固定版本的 profile 加载函数、Include YAML 解析器和补丁合成函数读取全部所选配置，要求所有选中 bundle 成功载入。版本与平台接纳、安装目录解析由本地夹具提供。源码扫描另行核对直接以审批事件字面量调用 on、once、$on 的站点。Web 的动态事件名来自已检查的转发表。[配置提取](extract-approval-profile.cjs) · [配置与注册差分](approval-profile-compare.cjs)

Cordis 每次普通注册都创建新的绑定函数。同一个原始函数注册两次，注销一次只移除对应的绑定。事件分派先通知观察器，再从该事件的注册表中按作用域取出回调快照。模型以生效的注册、注销及这次实际筛选的结果为输入。对于决定修改注册表的观察器，其同步变更计入取快照前的历史。拦截注册、加载失败、作用域筛选本身的副作用、绕过普通注册过程直接改表需要另行建模。[注册与筛选定理](ApprovalProfile.lean)

在已成功安装原生 Web 转发监听器的情况下，`history_dispatch_owner` 证明，如果后来注册的其他审批回调在本次调用中均被作用域排除或已被注销，工具能取得派发标签，就能反推出原 Web 回调仍在注册表中、确实被本次调用选中，而且是收到该事件的活跃 owner 连接返回了允许。是否仍在名单和是否被选中均由证明推导。若另有符合条件的扩展回调，应使用允许下游独立授权的来源定理。配置合成限定了已知处理器的启动条目。全部插件启动后可能产生的动态注册仍是部署层的证明义务。[Web 授权来源](WebApproval.lean)

三份配置与 32 段 Cordis 注册历史给出 227 项观测。另有 39 个场景沿实际注册、waterfall、Web 网关、审批服务及工具准备路径执行，得到 78 项组合模型观测，并保留此前的 117 项 Web 审批观测。测试使用内存中的 fiber effect，并将对象追踪简化为身份映射。[审批路径差分](web-approval-compare.cjs)

### 默认 Web 配置的审批答复来自哪一次挂载

Host 按转发表依次订阅事件，第二项是公开的 `approval/request`。浏览器的 `$on` 先在名称前加上网关内部前缀和实例标识。对任意实例标识和事件名，Lean 证明拼出的键都与公开审批键不同。固定版本的 AST 检查扫描了 3,340 个源码文件，在能直接读出方法名的 `on`、`once`、`$on` 调用中找到 700 处，逐处核对了其中 13 个首参数不是字符串字面量的调用。其余归入普通订阅的字面量共有 128 个不同键。[源码提取](extract-approval-sources.cjs) · [订阅站点清单](approval-subscription-sites.cjs)

`dispatch_from_mount` 从空审批注册表开始，允许转发器部分挂载、注销、重新挂载，也允许多个注册通过作用域筛选。若本次需要审批的工具请求取得派发标签，定理能定位到一次已注册第二项的挂载，证明该注册仍然生效，前面的处理器均已让行，且收到这次请求的活跃 owner 连接给出了允许。日志中同时有相同审批 ID 的提问和决定。`stock_dispatch_iff` 给出充要条件，包含答复时序、审计追加、策略、守卫和取消检查。[Lean 证明](ApprovalSources.lean)

16 个派发场景与 6 个挂载前缀共提供 81 项差分观测，覆盖同一网关替换转发源、旧注销句柄、部分挂载及浏览器私有事件名。结论适用于模型覆盖的普通注册历史。反射、任意计算的方法名、插件直接改注册表及额外安装的注册拦截器仍属于模型之外。这次检查使用内存连接和审计追加。[差分程序](approval-source-compare.cjs)

### Cordis 内置注册监听器能否接管 Web 审批

Cordis 在构造事件服务时订阅 `internal/listener`。以后每次执行 `on`，先运行作用域筛选选中的注册监听器，再决定是否向普通事件表添加回调。固定源码中，这个内置监听器只接管非全局的 `internal/update`。其余事件走普通注册分支。提取器从条件表达式生成 LemmaScript 输入，并检查回调的返回路径和 `on` 的后续分支。订阅扫描还逐处核对了 `internal/listener` 的字面量站点。Host 转发表和浏览器私有事件键均无法通过对应的动态注册添加这个监听器。[源码提取](extract-approval-sources.cjs)

`registered_dispatch_iff` 接受实际到达的注册和注销序列。对每次注册，无论作用域筛选是否选中内置监听器，公开审批表都与已有模型一致，因而可以把匹配 owner 的允许答复、两次成功的审计追加以及派发前的守卫和取消检查一起写成充要条件。该定理仍要求注册序列来自已覆盖的源码动作，未接管的注册按固定源码正常完成。第三方拦截器及上游插件启动失败需独立处理。[注册与派发定理](ApprovalSources.lean)

差分程序用真实的 Cordis 事件服务构造函数启动总线。新增的 132 项观测分别改变事件名、作用域筛选结果与 global 选项，比较监听器进入公共表还是 fiber 的本地表，并检查注销后两个表恢复原大小。上述 16 个派发场景和 6 个部分挂载场景也在该总线上重跑，合计 213 项 Lean 对照。测试中的 fiber effect 同步运行，作用域对象追踪采用身份映射。[差分程序](approval-source-compare.cjs)

### 等待 Web 审批时更换监听器

Cordis 进入一次 `waterfall` 时先取出符合条件的回调并复制到数组，后续每次 `next` 都从这个数组取下一项。此时安装的新转发源可以接受下一次提问。对已经开始的提问，`later_binding_cannot_answer` 证明新注册分配的序号无法成为答复来源。只注销 Cordis 绑定时，旧回调仍可能被本次调用访问。[快照与注册序号证明](ApprovalInFlight.lean)

关闭 Web 转发源还涉及两处状态。转发队列已经关闭时，尚未入队的回调会让行。请求已入队或已交给网关时，关闭会拒绝尚未结算的请求。网关已结算的值保持有效，后续策略、审计、取消及守卫仍可阻止工具派发。`dispatch_authority` 证明每一次成功派发都能追溯到取快照前的具体挂载、同一 Agent 的请求、源仍然开放且正在等待的那一步、收到本事件的 owner 连接，以及同一审批 ID 的提问与决定。[运行中审批证明](ApprovalInFlight.lean)

差分运行固定版本的 Cordis 总线、转发器、网关、审批服务和工具准备方法。12 种调度产生 74 项观测，覆盖入队后尚未交付、网关等待中、答复刚刚结算三个关闭时机，以及同一网关更换源后新旧请求的处理。涉及多个源的用例在共享总线上使用多个内存网关。`close` 表示这个注册代次的关闭已对队列及未结算请求生效，普通注销单独记录。模型以一次提问为范围，输入包含实际调用的事件键、答复时的连接与交付状态、Promise 和取消的先后顺序。网络认证、完整的事件循环和审计落盘另有边界。[差分程序](approval-flight-compare.cjs)

### DeepSeek 账号登录完成后，令牌写到哪里，页面看到什么

对默认 Web 的浏览器登录，平台交换成功后，Host 将响应中的原始令牌和配置的签发方放进版本 1 的 grant，写入 `deepseek-account-platform/default`。保存回调先检查取消信号，再用信号对象身份核对当前占有该凭据槽位的尝试。保存开始后，普通取消会等待这次提交完成。上一次登录留下的回调不能使用下一次登录的槽位。[源码提取](extract-signin-exchange.cjs) · [提交权限定理](SignInExchange.lean)

`confirmed_iff` 给出已进入交换阶段的一次登录何时报告成功。返回的令牌、完成页、截止时间、当前槽位和写操作均须通过检查。授权服务在本次运行期间还要观察到同一键的更新，并在结束时读到已配置的记录。观察通知本身只识别键。对于默认文件后端，锁内重读成功、更新监听器收到本次通知、描述记录之前没有其他写入时，`local_confirmed_iff` 把条件进一步落实到渲染、文件替换、提交后处理及释放文件锁。文件已经替换后，后处理失败仍可使页面报告失败。若 YAML 往返保留原记录的 grant 结构和负载字段，`cold_grant` 还证明冷读取到的版本、令牌和签发方正是写入时的值。[本地存储及报告定理](SignInExchange.lean)

`published_grants_private` 比较两次分别写入不同有效令牌的登录。固定公开的授权和完成地址、尝试 ID、语言、时钟、回调 nonce 和取消顺序，两次成功替换各自的文件并读到各自的 grant，页面最终状态的 JSON 文本、阶段序列、授权结果事件、浏览器回调状态码、应用写出的响应头与正文均相同。对未成功的路径，`public_substitution` 还要求两次令牌校验类别、外部操作结果和最终读取状态一致。URL 解析、URL 序列化、Zod 的非令牌字段校验以及存储读写结果是明确的输入。定理从交换阶段开始，范围限于列出的可见出口。[双执行数据保护定理](SignInExchange.lean)

差分经固定源码的账号登录方法、浏览器回调、授权服务和凭据提交方法运行。60 次登录包括取消、过期、写入及读回失败、错误完成地址、可选资料无效和重复登录，另有旧提交回调的生命周期检查。其中四次分别在两份真实临时凭据文件上完成首次登录和再次登录，每次都从新建的读取器读回对应令牌。平台响应与浏览器连接在本地提供，使用合成令牌。共 499 项 Lean 对照。[差分程序](signin-exchange-compare.cjs)

### DSH 登录授权码的来源与 PKCE 校验值的接收方

模型从一次本地登录尝试开始。回调的 Host、解析后的 URL 源、路径、方法、参数个数、状态值和登录阶段须同时匹配。处理函数同步占用响应句柄并唤醒当前尝试等待授权码的 Promise。对任意长度的回调序列，`accepted_iff` 列出接收条件，`exchange_evidence` 将交换请求中的授权码追溯到一次满足条件的回调，`exchange_stable` 证明后续回调保留同一份交换请求。[源码提取](extract-signin-transport.cjs) · [Lean 定理](SignInTransport.lean)

默认平台上的三个 POST 请求各有固定路径。初始化发送 S256 挑战值与 state，交换发送已接收的授权码、同次尝试的 verifier、回调地址和设备信息。已取得授权 ID 的尝试在取消信号生效且服务仍开放时，取消请求包含该 ID 和同一个 verifier。三个 Fetch 调用均指定 `redirect: 'error'`。模型给出传给 Fetch 的字段和值；浏览器发往本地监听地址的请求及浏览器最终收到的 302 是另一条通信路径。[账号协议源码](../../upstream/packages/account/deepseek-account/src/protocol.ts) · [请求字段定理](SignInTransport.lean)

差分执行原有 60 次离线登录并检查发给 Fetch 的请求，额外采集 200 项回调及请求观测。使用 Node 自带的 Fetch 和禁用联网的 MockAgent 对三个接口各返回五种重定向，15 次均验证只发生第一跳。Lean 以 Node 解析后的 URL、解码参数、随机值及挑战值为输入。交换结论以流程通过取消检查并取得有效设备记录、到达发送点为前提。它描述应用生成的请求。DNS、TLS、平台服务端和 PKCE 密码学性质超出此定理的范围。[运行对照](signin-transport-compare.cjs)

### 登录期间取消时，交换请求是否到达 Fetch 和网络

DSH 在取得回调中的授权码后检查取消信号，再等候设备凭据。设备读取失败、记录类型错误或 UUID 校验失败都会结束交换。若在设备读取期间取消，随后返回的设备记录仍然有效，DSH 会以已经取消的信号调用 Fetch。运行时创建 Request 时传播已有的取消状态，随后在调入网络处理函数前提前返回。服务仍开放且已有授权 ID 时，清理请求使用独立的注销信号。若交换已到达网络，随后才取消，已发出的请求仍可被对端观察到。[DSH 控制流提取](extract-signin-transport.cjs) · [当前 Node 内置 Fetch 的源码提取](extract-signin-fetch.cjs)

`fetch_iff` 与 `eligible_iff` 分别描述调用 Fetch 和通过其入口取消检查的条件。`write_from_bound_callback` 将条件接到真实回复的建模输入和已有凭据写入定理，追溯写入请求所属的登录回调、验证通过的设备 ID、已获授权的当前写入槽位，以及请求送往的平台。`stock_redirects_stop` 证明对任意提供的 HTTP 响应序列，三个登录端点在运行时的状态码及模式分支都不进入跟随重定向的处理函数。证明以可成功构造的请求、Node 的 AbortController 语义、Zod 对设备 ID 的校验结果以及所给平台回复为前提。DNS、代理和对端的内部处理仍在范围之外。[组合定理](SignInTransport.lean)

20 次独立调度使用 DSH 的账号方法、Zod、内置 Fetch 和禁止联网的 MockAgent，覆盖读设备前取消、读取期间取消、已收到网络响应后取消和正常完成。设备输入包含读失败、缺失记录、错误类型、无效 UUID、已有设备以及首次创建设备。100 项 Lean 对照分别观察调用参数、信号、进入本地 dispatcher 的请求、提交的 grant 和清理请求。另有 15 项原生重定向对照。这次验证使用 Node 26.4.0 内置的 Undici 8.5.0；提取器在运行检查时读取当前 Node 的对应源码分支。[离线调度](signin-device-compare.cjs) · [重定向对照](signin-transport-compare.cjs)

### 登录写入的凭据在重启后用于哪个请求

固定本地 Web 部署中，从一次确认成功的登录开始，`confirmed_account_use` 将文件替换、冷读取、记录查找、账号授权头和重定向策略连在一起。重新打开的文本须与本次发布的文本一致，YAML 解码须保留 grant 包装与登录负载，整个 records 节须被本地存储接受。资料、余额和登出请求的接收方是 `https://platform.deepseek.com`，通知列表、通知正文和通知事件的接收方是 `https://harness.deepseek.com`。六种操作在到达各自发送点时，都只在一个 `x-dsh-auth-token` 头里放入原始登录令牌，Fetch 规范化保留其全部字符。对这六种请求，任意 HTTP 重定向响应序列都不会触发下一跳。[从登录到账号请求的定理](SignInAccountUse.lean)

`read_evidence` 还适用于来源未知的冷读取文件。任何成功构造的账号请求都要求完整记录节解析成功、固定键下存在 grant、版本恰为 1、签发方精确匹配默认平台且令牌为当前记录中的值。文件中其他记录也参与解析。原始令牌经过 Fetch 后仍逐字符相等的结论使用登录返回令牌的可打印非空 ASCII 限制。Node 的 ByteString 上限、边缘空白和禁止字符从本机内置 Fetch 提取并由 LemmaScript 翻译；两个方向的字符串裁剪在 Lean 中建模。[运行时分支提取](extract-signin-fetch.cjs)

差分从原装登录流程的四份首次或重复登录结果取样，对每种操作复制同一份文件并用空缓存打开。原装账号方法及协议经过真实 Node Fetch，离线 dispatcher 记录最终 URL、方法和认证头；登出后再用新读取器确认本地记录已删除。另有九种文件变体以及独立的 Fetch 字符边界检查。对于已有文件中的旧令牌，`wire_value_iff` 还区分了空白被移除后发出空认证头，与非法字符导致请求无法构造这两种结果。首次和重复登录都包含覆盖全部 94 种允许字符的令牌。定理以可工作的版本 1 文档解码、同一份已发布文件和操作已到达发送点为前提，范围止于 HTTP 请求分发。[端到端对照](signin-account-use-compare.cjs)

### 默认登录文件的 YAML 往返

DSH 自建的版本 1 文件先写设备记录，再写默认账号 grant。两个记录都是块映射。对这种布局，`document_roundtrip` 的输入是整份文本生成时的设备 ID 和任意有效登录令牌。Lean 中的读取器只拿到文本，自己取出设备行、定位账号记录、检查版本和签发方、从首字符识别标量样式，再处理引号、转义和续行。定理证明两个字段逐字符读回原值。`file_determines_grant` 还证明两次生成的文件字节相同时，设备和令牌也分别相同。[完整文本模型和定理](GrantYamlDocument.lean)

`confirmed_fresh_use` 把这一布局的渲染结果接入原有本地提交模型。成功回执意味着本次文件替换发布了指定文本；用这些文本冷读取账号后，六种账号操作各自在满足发送条件时使用原始令牌和固定接收方。定理的环境是有效的设备 UUID、默认账号平台、这一文件布局以及冷读取时仍可读到发布内容。其他有效 YAML 文档仍可使用较一般的冷读取定理，其中解码器和字段保真是显式前提。[账号请求定理](GrantYamlDocument.lean) · [一般冷读取定理](SignInAccountUse.lean)

固定 `yaml@2.9.0`。提取器检查参与的 DSH 与 YAML 源文件哈希，从 TypeScript AST 和库的标量规则生成 LemmaScript 函数，包括记录字段及顺序、指示字符、普通标量的部分标签选择、引号转义和折行索引。数字标签的判定、可打印 ASCII 上的序列化、读回循环与块映射识别在 Lean 中实现。`scalar_roundtrip` 对所有有效登录令牌和任意原子边界处的续行安排成立，`all_fold_offsets` 验证扫描时选取的偏移位于完整字符或转义对之间。这一模型覆盖空格以上的 94 种可打印 ASCII 字符，恰好对应 DSH 的交换令牌校验。[标量证明](GrantYaml.lean) · [源码提取](extract-grant-yaml.cjs)

347 次用 DSH 写入器和解析器运行的对照检查了样式、标签选择、实际标量文本以及读取值，另外检查了 273 种数字或近似数字拼写，共 1,661 项 Lean 观测。完整登录流程中，四份真实临时文件产生 32 项附加观测，分别核对整份文本、读回字段和六种账号请求在离线 Node dispatcher 的 URL、方法与认证头。覆盖首次和再次登录，以及长令牌的折行。保留注释、自定义标签、别名及任意其他字段的整文档编解码仍在此完整文本定理范围之外。[标量差分](grant-yaml-compare.cjs) · [登录文件差分](signin-account-use-compare.cjs)

### 退出登录后，账号令牌还能用于哪些请求

固定版本 DSH 在退出时先读取账号记录。写入器拿到文件锁后另读一次磁盘。删除账号记录只保留设备记录，随后才通知监听器并释放锁。账号服务等删除返回后，用最先读取的令牌启动后台撤销。模型分别接收这两个读取点实际看到的文本，覆盖另一个本地写入者在两次读取之间登录或退出的情形。[账号服务](../../upstream/packages/account/deepseek-account/src/index.ts) · [本地删除](../../upstream/packages/credentials/credentials-local/src/index.ts)

`login_through_logout` 从默认设备和账号布局的成功登录回执出发。如果本次删除确实替换了同一文件，重开的文件文本只含原设备，六种账号操作均取不到账号令牌。删除后的通知或解锁即使失败，也不改变已经发布的文件。对固定版本公共授权入口，`published_authorization_origin` 进一步证明，若后续请求仍获准，每一个认证头都来自这次选中的独立 API key 引用。后台撤销可以继续使用退出时捕获的账号令牌。在锁内仍有账号记录时，发出撤销要求删除已发布、回调及解锁成功、服务可用。若另一个写入者已经删除记录，本次无须再重写也可以发起撤销。默认撤销最多六次。[跨层定理](GrantLogout.lean) · [授权选择](Authorization.lean)

差分检查从四次真实登录写出的文件出发。每份文件驱动九种退出情形，包含耗尽重试、删除后监听器抛错、删除前读失败，以及两个本地写入者先后修改同一文件。逐次核对整份文件、冷读得到的设备和账号、原装授权服务的结果和离线 Node Fetch 收到的撤销请求。独立 API key 的读取结果和服务端应答由测试提供。授权证明覆盖重新读取此次发布内容的调用；先前已发出的网络请求、远端是否最终作废令牌、备份或任意已有 YAML 布局均在其范围之外。[磁盘与授权差分](grant-logout-compare.cjs)

### 退出时，正在读取或使用账号令牌的请求

账号服务在等待读取凭据前捕获当前 `AbortController` 的信号。发布退出通知时，服务先安装新控制器，再同步调用监听器，最后在 `finally` 中取消旧控制器。`retired_exact` 用任意有限个通知的开始和结束描述各控制器的状态。`finally_retires_capture` 证明即使监听器嵌套发布或抛错，走完本次通知就会取消本次替换的旧控制器。[账号服务](../../upstream/packages/account/deepseek-account/src/index.ts) · [控制器历史与取消证明](AccountFlight.lean)

`local_removal_and_inflight` 把默认本地凭据文件的成功删除接到正在授权的请求。前提包括文件替换成功、删除回调和解锁成功、撤销调用的同步准备正常返回，以及退出通知已经走完。在这条路径上，新读取器得不到账号令牌，退出前捕获信号的账号请求即使稍后才拿到有效令牌，也过不了原生 Fetch 的发送检查。Messages 适配器在扩展准备之后检查合成信号，两个 Web 入口在调用 Fetch 前检查调用方信号，并把合成信号传给 Fetch。在这两处信号检查中，独立 API key 不绑定账号的退出信号。对已进入本地 dispatcher 的请求，后续退出会改变信号状态；远端是否已收到或处理数据需要另行观察。[不同入口的检查位置](extract-account-flight.cjs)

差分对照从默认凭据文件和原装授权服务开始，使用真实 AbortController 和 Node 26.4.0 内置 Fetch。离线 dispatcher 按实际入口记录带认证头的请求。42 次传输调度覆盖账号与独立 API key、读取期间完成真实退出、监听器抛错、发送前取消、进入 dispatcher 后取消，以及调用方主动取消。另对嵌套监听器执行轨迹、退出是否发出通知做对照。模型描述默认文件和选定的三个发送入口；传输准备采用固定输入，认证服务和主机组件使用同一实例。通过发送检查之后仍可能有其他传输故障。[源码差分](account-flight-compare.cjs) 模型列表走独立的凭据回调，该回调只取 `headers`；模型列表的缓存和取消规则见下节。[模型列表的凭据回调](../../upstream/packages/llm/llm-deepseek-account/src/index.ts)

### 退出后，旧模型列表请求能否改写新目录

默认账号的模型列表缓存自己创建请求和取消控制器。同一账号的两个调用方可以等同一个请求，其中一方取消等待，共享请求仍可继续。退出删除默认账号凭据后，下一次能读到该文件且未被取消的目录查询会清除旧目录、取消缓存持有的请求，并向调用方返回空模型列表。[缓存源码](../../upstream/packages/llm/llm-deepseek/src/listing-cache.ts) · [查询和取消定理](CatalogFlight.lean)

`historical_load_after_logout` 从旧请求实际获准开始。它允许中间经过任意有限次查询、回包、清理或失效。假定凭据删除已发布，下一次冷读取观察到删除后的默认文件，缓存仍开放且持有账号作用域，切换前的 JavaScript 代数计数器小于 2⁵³。Lean 证明本次查询不会发出 HTTP 请求，提供的目录为空。即使后来重新登录、启动了新的查询，旧请求的成功或失败回调也无法改写目录，旧请求的清理也无法清掉新请求。前者依靠代数比较，后者依靠 Promise 对象身份。模型用新编号表示对象身份。定理约束本地缓存，网络对端的状态在证明范围之外。

两个判断由固定源码表达式经 LemmaScript 翻译；缓存调度、Promise 身份和文件读取的衔接由手写 Lean 模型描述。源码差分使用本地凭据文件、原生 Fetch、离线 dispatcher 和可控的回包交付顺序。18 组调度产生 560 项观测，覆盖退出、以相同或不同令牌重新登录、主动失效、关闭和超时，并交叉检查旧请求成功或失败。[提取器](extract-catalog-flight.cjs) · [源码差分](catalog-flight-compare.cjs)

### 退出账号时，哪些运行中的任务会被取消

DSH 默认账号插件在确认退出和收到退出通知时分别查询任务注册表。AgentLoop 准备请求时，把本次配置的 provider 写入会话的 `request/context`；元数据完全相同就复用上条记录。Session 只折叠尚未读过的事件，其他事件即使提到 provider，也不会改变这项绑定。Lean 证明分段折叠与整段折叠相同，且本次绑定后总能读到本次 provider。这条日志记录发生在发送前。[绑定来源](../../upstream/packages/core/agent-loop/src/agent.ts) · [会话读取](../../upstream/packages/core/session/src/index.ts)

确认时，插件报告当前是否存在“对外显示为运行中，最近绑定到 deepseek-account”的任务。执行取消时，注册表先返回一份对象列表，再逐个读取对象当时的状态和路由；维护阶段对外显示为空闲。候选范围以注册表列出的对象为准，同步回调可在轮到下个任务前改变它的路由。两次观察到相同状态时，确认报告为真，当且仅当取消循环至少调用一次 `cancel`。[监听与报告](../../upstream/packages/llm/llm-deepseek-account/src/account-tasks.ts) · [选择定理](AccountTasks.lean)

`published_signout` 把默认本地 grant 的成功删除、退出通知、任务筛选和旧凭据信号的取消串起来。要求删除已发布、后处理和解锁成功、撤销准备正常，并显式建模通知是否送达到插件。正常完成遍历时，匹配的任务收到 hook 原因 `deepseek-account/signed-out`。该次直接调用保留收件箱、尚未接纳的输入和唤醒标志；已取消的信号保留首次原因。已在途的账号请求遇错时，其 finally 也会检查凭据信号，此时已取消就按当时的注册表再筛一次。证明覆盖同步取消边界，任务和外部工具的最终停机依赖它们对信号的处理。[取消与重复回调定理](AccountTasks.lean)

提取器从固定 TypeScript 源码投影状态与路由判断，交给 LemmaScript；会话折叠、对象遍历、事件交付和 AbortController 的首次取消语义用 Lean 描述。对照执行原始 TypeScript 方法和原生 AbortController，调用方提供注册表、事件分发和调度。12 组监听与请求错误调度，加上 36 次本地文件退出流程，共 1,088 项观测。包括相同或改变路由、重复取消、移除监听、清理抛错，以及第一个任务的同步监听改变第二个任务并新注册第三个任务。[源码提取](extract-account-tasks.cjs) · [差分对照](account-tasks-compare.cjs)

### 取消信号、回合结束记录和冷恢复

默认账号退出成功发布本地删除、通知送到插件，且插件检查到一个仍在运行的账号任务时，Agent 的活动信号会收到取消。对原先未取消的控制器，若本回合在 catch 里读到这次取消，且公开的原因字段保持原值，AgentLoop 为这个回合选择 `aborted`，并记录 `hook` 和 `deepseek-account/signed-out`。原始异常、信号原因上另加的 stack 等属性不会进入这条取消原因。按固定的会话控制器规则，这个回合失去手动继续上次失败的资格。定理针对这条记录；错误事件、其他日志和其他重试入口有各自的规则。[驱动与原因复制](../../upstream/packages/core/agent-loop/src/agent.ts) · [继续资格](../../upstream/packages/api/session-controller/src/continuation.ts)

`logout_to_reopened_turn` 把账号文件删除、插件对该任务的检查、活动信号和会话记录接起来。回合已打开，执行已走到结束处理，且这次结束记录实际进入 Session 时，定理给出该次 `turn/start` 和 `turn/end` 的确切位置。在同一会话的 JSONL writer 收到这条记录、覆盖它的 flush 成功、文件和 codec 满足原有读回条件时，重新打开的文件在这两个位置保留对应记录。中间可以有其他事件，之后也可以继续写。文件写入和同步由包含这条记录的批次回执支持。[联合定理](TurnEvidence.lean) · [文件读回条件](ResultReadback.lean)

取消时刻和写入时刻分别影响证据。进入回合前信号已经取消，本次调用不会生成新的回合结束记录。若驱动已经选定正常结束或错误，稍后才取消，结束记录保留已选原因。若恢复待接纳输入或补写延后的 `step/end` 时抛错，驱动到不了最后的写入。反过来，结束记录进入 Session 后，后续清理抛错仍可留下这条记录。磁盘只留下合法的未闭合回合且修复成功时，恢复生成的结束原因是 `interrupted`。此时只能据此判定之前的回合没有留下结束记录。[恢复定理](TurnEvidence.lean) · [冷修复源码](../../upstream/packages/core/session/src/repair.ts)

提取器把两个收尾条件、原因字段选择以及继续资格的允许码集合和判断交给 LemmaScript。Lean 手写部分描述 catch 的观察时刻、先后发生的操作和写入失败位置。差分直接运行固定版本的 `turn()`、`Agent.cancel`、Session、文件 writer 及恢复代码。47 次回合调度包含 26 份实际落盘并连续恢复两次的文件，覆盖普通 JSONL 与 zstd；其中 6 次调度从真实本地凭据文件执行退出，分别检查退出成功以及删除发布后回调抛错。共 276 项 Lean 观测。模型提供方和工具体由夹具控制，这里证明到日志与恢复边界。[提取代码](extract-turn-evidence.cjs) · [差分代码](turn-evidence-compare.cjs)

### 工具已开始后，取消会不会阻止本地文件发布

固定版本的 DSH 在 POSIX 上执行 `write`，会把本次回合的信号和工具包装层提供的信号合并。文件工具解析目标和写入意图，沙箱检查路径，本地 writer 在目标的同一目录准备临时文件。源码在创建父目录之前、之后，以及临时文件写入、同步、关闭之后检查取消。最后一次检查之后，受保护的创建用 `link`，更新和无条件写用 `rename`。定理中的“发布”指目标名称对应的内容发生切换；父目录、临时目录和文件在此之前就可能已经创建。[本地写入源码](../../upstream/packages/fs/fs-local/src/fsio.ts) · [工具分派源码](../../upstream/packages/core/tools/src/pipeline.ts)

`local_logout_before_publish` 证明，默认本地账号删除已发布、退出通知已送到插件，且正在写文件的账号任务在准备临时文件期间首次收到取消时，该调用不能向目标发出发布操作。`changed_destination_authorized` 将确实改变目标内容的发布关联到同次路径检查和写入意图。工作区模式下能定位到重新解析的目标以及批准的根目录。`synced_before_publication` 把准备阶段细化到成功的文件创建、初始权限设置、写入、文件同步与关闭。受保护的创建还检查 `link` 执行时是否已存在另一份文件，两次检查之间出现的创建者保留自己的内容。[路径、准备与取消定理](WriteCancel.lean)

`file_and_turn_evidence` 说明同一次操作可以留下三种一致的观察：文件的新内容已经发布，工具在正常返回边界被判为 `ABORTED`，回合在 catch 读到同一账号取消后记录 `aborted`。在对应 writer 成功 flush 且文件可读的前提下，可以重新定位该回合的起止记录。文件发生变化与回合为何结束各有独立证据。发布后的探测抛出带类型的文件错误时，分派保留该错误码。定理将 POSIX 发布调用的成功和同一目标在该时刻的旧内容作为主机输入；发布后其他写入、掉电后的文件内容、Windows 的发布规则另有边界。

LemmaScript 翻译提取出的取消判断、操作选择和临时文件准备顺序。Lean 将分派、沙箱、文件系统和回合记录模型接起来。85 组对照使用真实 POSIX 临时文件，记录实际发出的发布操作、重新读取的字节、准备顺序和工具返回值，生成 388 项 Lean 检查。其中 12 组从本地账号文件执行退出，运行原始 `turn()`，把会话写入普通 JSONL 或 zstd 文件，并在副本上连续恢复两次。测试控制模型步骤、主机调度、固定策略和故障注入位置。[源码提取](extract-write-cancel.cjs) · [文件与回合对照](write-cancel-compare.cjs)

### DSH 普通子进程的退出确认（O3）

服务在 `handle.done` 成功或失败后调用无取消期限的 `waitForExit()`。只有这个等待也成功，`spawn` 安装的回调才从 `live` 移除该句柄。主动销毁服务时，直接结果和受管范围退出同时等待。直接结果报错可以继续清理，范围观测报错会使对应的清理失败，即使直接结果仍在等待。

LemmaScript 从固定源码提取终止、发送信号、已确认退出和重试的四个判断。Promise 回调的先后关系在 Lean 中按事件翻译，每一步处理到本次回调和微任务完成。差分检查运行原始服务和句柄方法，控制后端回执和时钟，覆盖 22 组生命周期顺序和 18 组销毁顺序。另检验两个等待者共享一次后端观测，以及一个真实子进程自然退出的路径。操作系统后端报告的准确性和终端句柄是独立的证明边界。[证明](ProcessExit.lean) · [源码提取](extract-process-exit.cjs) · [差分检查](process-exit-compare.cjs)

### DSH 回退后端的退出证据（O3）

默认普通子进程在 macOS 上走回退后端。Linux 选择可用的 user-systemd scope，Windows 选择可用的 Job；选不到才走各自的回退。对回退路径，`removed_has_backend_evidence` 从普通句柄的自动移除追溯到同一段历史中具体一次停止读数，包括先被信号路径观察、后由等待者复用的读数。Windows 回退读的是直接子进程的退出码和信号。POSIX 的组探测报告无此组时结束，权限不足时继续等待，其他错误时查看直接子进程的状态。没有 PID 时后端直接结束等待。

Linux 的组探测成功且直接结果已结算时，还会读取进程表。已缓存成员仍在运行会阻止确认。如果目录可读、实际读到至少一个匹配组的静止成员、且未读到任何匹配组的运行成员，这一轮可判定停止。目录不可读或没有读到该组成员时，保持等待。`posix_stop_excludes_executing_member` 给出从读数推断组内已无运行成员所需的条件，包括成功取得 PID、对存活组的探测可靠、以及 Linux 读取至少覆盖一个实际在运行的组成员。

LemmaScript 翻译了后端选择及 `alive()` 的条件和返回值。异步轮询、读取进程表和回执交付顺序由 Lean 单独描述。差分运行原始 TypeScript 读取和等待函数、服务登记回调，覆盖 576 组轮询输入、512 组 Linux 进程表读数、24 组模式选择和 4 条登记表轨迹。在本机以注入的系统调用结果覆盖平台分支。这些测试不需要真实的 systemd 或 Windows Job。[证明](FallbackRange.lean) · [源码提取](extract-fallback-range.cjs) · [差分检查](fallback-range-compare.cjs)

### DSH 在 Linux 原生 scope 中确认退出（O3）

普通子进程选中 Linux 原生后端时，DSH 为本次启动生成单元名，用它构造 systemd-run 的启动选项，并查询同名的 scope。查询成功时，先校验属性行，再读取加载状态、活动状态和可选的任务数。查询期间发生信号投递会使已返回的旧回复失效。查询承诺本身拒绝时，该次观察报错；后端返回非零状态时，源码用诊断文本识别单元不存在。Lean 将这次正则匹配结果作为输入。

`removed_has_scope_read` 把普通句柄的自动移除追溯到同一次观察历史里的具体查询及其启动状态。加载过的单元进入 inactive 或 failed 可以结束等待。单元不存在时，已经建立过 scope，或直接进程已结束且启动请求仍在，也可以结束等待。对于仍处于活动阶段的单元，必须已请求终止、任务数明确为零，且直接进程已结束或启动请求文件已被消费。遇到强制终止失败且还需要等待直接进程时，等待完成后重新查询；直接进程结算本身不产生 scope 退出回执。

LemmaScript 翻译单元名构造和源码中的状态分支。Lean 补写 systemctl 属性解析、异步查询和回执顺序。268 个单次查询及 5 条登记表历史产生 282 项对照。包含完整的本地 Linux 分支从创建真实启动文件、生成单元名到退出清理的路径；测试替换系统命令、直接进程及等待时钟，本机没有启动 systemd。定理说明 DSH 根据什么报告退出，进程组或 cgroup 在操作系统中的真实状态依赖同一用户管理器对该单元的报告。[Lean 定理](SystemdScope.lean) · [源码提取](extract-systemd-scope.cjs) · [差分检查](systemd-scope-compare.cjs)

### Windows 原生 Job 的退出回执（O3）

普通句柄的父进程独立等待直接结果和受管范围退出。runner 启动前的进程错误可以完成范围清理，同时直接结果报错。runner 已启动时，范围成功结算需要父进程已接受一个有效的私有 IPC 结果，并观察到同一 runner 以零码、无退出信号结束。结果可以晚于退出通知到达；正常退出后仍缺结果时，IPC 断开会使等待失败。已结算的 Promise 保留第一次结算的结果。

对已取得原生 Job 的运行，`acquired_removal_has_zero_accounting` 将登记表移除追溯到 runner 正常退出之前的零活动进程计数和成功关闭 Job 句柄，并要求结果发送已获确认。普通启动的原始分配、轮询、关闭表达式都取自同一个 Job。父进程的零退出通知以操作系统报告的是该次 stock runner 的退出码为前提。启动前取消、找不到程序等路径允许以有效的错误结果结束；这些路径可以从创建目标之前返回。

LemmaScript 翻译父进程结算条件、计数和句柄选择，Lean 补写两侧异步回调及 Promise 的首次结算。差分执行 35 组父进程回调顺序、8 个被拒绝的 IPC 包、10 条连接服务登记、runner、原生进程创建与 Job 查询代码的历史，产生 102 项 Lean 对照。Win32 API、FFI 内存槽、进程和 IPC 调度由测试控制，实际执行的 DSH 代码负责分配、恢复、解析和关闭。[退出证明](JobExit.lean) · [源码提取](extract-job-exit.cjs) · [差分检查](job-exit-compare.cjs)

### DSH 交互式终端的退出与释放（O3）

默认本地服务为每个 PTY 保存一个句柄。启用 shell 活动监视时，顶层 shell 的退出通知会结算直接结果，句柄仍可留在登记表。服务移除句柄时，`removal_requires_teardown` 可从事件历史中找到一次成功的终止尝试。它需要本次后端的退出证据、监听器清理和活动监视清理都成功。清理报错后可以重新调用 terminate。

Linux 原生 scope 的成功证据包含顶层退出和同一次范围观察取得的 systemd 停止读数。首次等待超时，升级信号之后仍等待原来的观察。首次观察本身报错时，再次观察成功仍保留首次错误。回退路径要求关闭 shell 前后两次清理都没有观察到存活的后代。追踪后代时，采用新进程身份需要在当次进程树中核对启动时捕获的根 PID 和启动标识。Windows 回退可以根据已捕获根身份的存活读数确认 shell 消失，补发空退出结果前还要复查。定理以系统实际返回的进程快照为输入。

浏览器消费完输出并取得直接结果后发布退出状态。读流或直接结果报错会发布失败状态。浏览器关闭还要等控制器释放和屏幕等资源清理完成。差分执行固定源码中的服务、终端句柄、Linux scope 观察、浏览器和保留管理器。默认检查包含 24 组受管调度、8 组回退调度，以及身份、失败重试和页面关闭历史，共 91 项 Lean 对照。Linux 管理器响应、Windows 进程读数和时序由测试提供。本机 macOS 可把 `DSH_MAC_NODE_PTY_ROOT` 指向按上游锁文件解包并应用上游补丁的 `node-pty@1.2.0-beta.15` 包目录，追加真实 PTY、真实进程身份和退出码的对照，共 93 项。LemmaScript 翻译从固定 AST 提取的条件，Lean 补写异步观察和释放次序。[退出与移除定理](PtyExit.lean) · [源码提取](extract-pty-exit.cjs) · [差分对照](pty-exit-compare.cjs)

### Pi 的凭据检查输出（D2、O3）

`pi auth check` 经过参数校验后，先按请求的 provider 或解析出的模型检查认证状态。默认纯文本输出状态，JSON 还带 provider、认证类型或失败原因。开启刷新时，检查就绪和导出凭据是两次独立的认证观察。只有命令含 `--credentials` 且首次检查就绪，才进入导出读取；第二次读取可以失败，也可以选到新值。`status_only` 证明在提供者和公开就绪结果相同时，任意替换导出读取中的秘密都保持 stdout 的 UTF-8 字节及退出码相同。该规格覆盖成功通过参数校验并写入标准输出的 check 命令，字符串取 Unicode 标量值。

`--no-refresh` 使用同一个只读存储实例。对健康、已注册且支持 OAuth 的 provider，若经完整校验的 auth.json 对象在该 provider 下有 OAuth 记录，检查只依赖类型和处理器是否存在。`readonly_key_substitution` 对两份文件给出相同输出和退出码的定理，允许 access、refresh、有效期以及其他有效条目同时改变。`file_release_source` 把此模式明确输出的非空凭据追溯至该 provider 自己的 access 字段。它以 JSON.parse 已解码的自有字段及其类型为输入；运行时额外设置的 API key 不在这条文件定理的假设内。报告 ready 表示配置检查通过，对令牌在远端仍然有效没有作判断。空 access 在显式导出时得到 not_ready，纯文本模式写出一个换行，JSON 模式省略 credentials。

LemmaScript 翻译固定源码的参数标志、导出条件、存储选择、记录校验条件、退出码和行结束符。Lean 补写异常分支、两次读取和 JS 输出格式，复用已有认证头与 JSON 编码模型。差分运行原始参数解析器、命令处理器、状态查询与输出逻辑，核对 240 组完整 stdout 和退出码。其中 72 组通过真实临时 auth.json、原始只读存储、运行时凭据包装和模型注册表检查方法，覆盖 UTF-8 BOM、整文件校验、替换文件后继续读缓存、空密钥和过期令牌。通用路径的提供者与模型解析结果、刷新结果和 I/O 故障由测试提供。[Lean 定理](PiCheckOutput.lean) · [源码提取](extract-pi-check-output.cjs) · [CLI 差分](pi-check-output-compare.cjs)

### Pi 的两条显式凭据打印命令（D2）

`pi auth print-api-key` 和 `pi auth print-bearer-token` 从参数读取 provider 或模型名。若只指定 provider，Pi 可以查询尚未列有持久凭据的 provider，例如使用其环境变量。若只指定模型，Pi 分别在列有凭据的 provider 目录内解析模型，并保留匹配项。API key 命令跳过快照中 OAuth 类型的条目，bearer 命令只查询快照中类型为 OAuth 的条目。列表快照和后续实际认证读取可能观察到不同状态。类型结论适用于该快照。

`cli_sink_authority` 从命令和校验后的参数追溯到认证查询、provider、非空原值及行结束符。在内置 provider 的规范拼写下，模型查找保留对应 provider。`stdout_iff` 证明了写入标准输出要求所有合格查询正常返回，且恰有一个候选贡献非空值。这两个条件也足以触发写入。不同 provider 返回相同字节仍按两项计数。后一次查询报错时，之前得到的值也不会写出。歧义诊断采用匹配 provider 的名字。`ambiguity_names_public` 证明改变值而保留每项公开的命中、归属和失败状态时，该名字列表保持相同。

对原装 DeepSeek 的直接 API key 打印，进一步追溯到该 provider 的存储键或其声明的环境变量。对原装 ChatGPT OAuth 的直接 bearer 打印，使用已有的持锁刷新定理区分首次读取、锁内复用以及刷新并按要求写回的令牌。打印请求默认传入 30 分钟的最短有效期，显式值传递给同一解析器。有效期判断使用源码中的采样时刻。通用输出定理对其他 provider 以它们实际返回的认证结果为输入。

LemmaScript 翻译命令分派、参数拒绝、凭据类型跳过条件、默认期限、计数判定和输出换行；Lean 描述候选查找、逐项等待、错误和最后一次输出。模型名称解析针对同一规范 provider 的候选池，复用源码的前缀、thinking 后缀分解以及宿主大小写、排序结果。模型投影跟踪用于凭据查找的 provider 和模型 ID。已有认证头模型处理 API key 与 Bearer 值的提取。

差分执行固定源码的 CLI 解析、模型查找、打印循环和标准输出调用。144 组候选组合、18 组提前退出、10 组真实临时凭据文件与 OAuth 读取场景、8 组 DeepSeek API key 读取场景产生 325 项 Lean 对照。OAuth 刷新执行原始文件锁、解析和写入逻辑，服务端令牌回复由测试提供。其余通用 provider 使用受控的认证读取；对照还检查了实际查询的 provider、模型 ID 和有效期选项。[证明](PiPrint.lean) · [源码提取](extract-pi-print.cjs) · [命令对照](pi-print-compare.cjs)

### Pi 的凭据诊断与刷新后的退出状态（D2、O3）

两条凭据打印命令在运行期遇到普通异常时，stderr 只写一行 `Error: Failed to resolve credential`。只有真正的 `AuthCommandError` 会公开自身消息。命令参数和 provider 名可以进入公开消息。对无色终端，模型给出含换行的 UTF-8 字节；对有样式的输出，比较两边使用相同的颜色函数。字符串域为 Unicode 标量序列，命令在新的 CLI 进程中运行，stderr 正常接受写入。

`failure_position` 定位第一个符合凭据类型条件且抛错的读取。`secrets_preserve_stderr` 证明，在各次读取能否取到非空凭据、provider 身份、异常类别及公开命令消息保持相同的条件下，替换凭据内容和普通异常详情保持 stderr 字节及退出码相同。`auth check` 在内层捕获凭据检查异常，正常完成结果输出时 stderr 为空；外层仍处理校验或输出失败。[凭据诊断定理](PiAuthDiagnostic.lean)

`stored_but_too_short` 同时描述三个观察点。当锁内刷新成功、新令牌按源码写回、随后发现剩余有效期仍低于打印要求时，存储模型已有新令牌，stdout 没有凭据，stderr 给出通用错误且退出码为 1。差分在临时 auth.json 中执行原装刷新，命令返回后重新打开文件核对 access 和 refresh。它还覆盖初读后记录被删除、持锁时读不到 OAuth 记录的情形，得到无可用令牌的命令消息。磁盘结论指文件写回成功，断电后的持久性另需文件系统保证。

LemmaScript 翻译从固定 TypeScript AST 提取的消息模板、异常选择、用法和退出码。Lean 组合逐项读取、异常传播、打印分支和已有刷新模型；所选模型及部分外部调用结果是输入。与源码新增 186 项 stderr 字节及退出码对照，含真实 Node Console、无颜色输出、两种异常的不同捕获位置和同步写出异常。令牌服务器使用测试响应。[提取器](extract-pi-auth-diagnostic.cjs) · [差分](pi-print-compare.cjs)

### Pi 内置 MCP 服务器与登录凭据的接收方（P3、D1）

会话开始时，内置 MCP 扩展先读取 agent 目录的 mcp.json，再按当前项目信任状态决定是否读取项目文件。两份文件出现同名服务器时，项目可以覆盖启用状态和工具暴露设置，也可以用完整条目替换服务器。对配置文件注册的服务器，`file_provider_origin` 证明，只要合并结果仍有 Pi provider 凭据绑定，其原始 URL 和 provider 名就必须同时等于全局文件处理完成后同名条目的绑定。这个性质允许受信项目启用原本关闭的服务器。默认信任扫描会把项目 mcp.json 计入需要决定信任的资源。[文件与信任定理](PiMcpAuthority.lean)

`registry_request_origin` 将一次使用 Pi 登录凭据的初始 HTTP 分派追溯到全局配置的同一条记录、该 provider 的本次 getAuth 回复及其 apiKey 字段。仅返回认证头、没有 apiKey 或查询抛错时，注册表不会提供这个令牌。原有静态 Authorization 头可能继续存在。提供了非空 apiKey 时，传输会以 Bearer 值覆盖先前的头部，并经过 Fetch Headers 的字节校验与首尾空白规范化。对于经过 HTTP provider 校验的条目，定理还要求协议为 HTTPS，或者协议为 HTTP 且解析出的主机名是 localhost、127.0.0.1、[::1] 之一。URL 的标准化结果作为宿主输入。

关闭已启动且具有会话 ID 的传输时，DELETE 重用最近一次已经完成读取的值。`file_close_origin` 给出同一连接的全局绑定和最近一次读取的来源。读取发生在请求检查取消之前，因此被取消的请求也可能改变以后 DELETE 用到的凭据。新读取为空或失败时，先前的 provider 令牌也不会继续留在这个缓存中。[请求与关闭定理](PiMcpAuthority.lean)

LemmaScript 翻译固定 TypeScript 的覆盖字段名单、覆盖判定、项目凭据限制、启用判定和 Bearer 前缀。Lean 描述两个文件的逐项合并、同名与命名空间冲突、读取顺序和传输头部。定理的文件边界是解析后按原顺序枚举的常规服务器配置，URL 协议、主机与准入规则已单独建模，其他字段的验证结果和 URL 解析结果是输入。差分实际执行两个验证器、默认文件加载器、连接构造器、注册表取键和 HTTP 传输，使用临时文件、合成凭据和进程内 Fetch 接收器。242 种文件与信任组合、1,311 次请求及 12 组关闭历史共计 2,775 项 Lean 对照。这里检查文件注册的服务器与 Pi provider 认证；外部扩展注册、独立的 MCP OAuth、配置头求值和 TLS 对端各有单独的边界。[源码提取](extract-pi-mcp.cjs) · [差分](pi-mcp-compare.cjs)

### Pi 内置 MCP 重定向后的凭据接收方（D1、D2）

在使用原装 Fetch 的 CLI 里，MCP 发送 JSON 消息、打开 SSE 流和关闭会话分别从 POST、GET 和 DELETE 开始。配置与令牌读取的定理现已接到锁定版本 Undici 的分派序列。`exact_prefix` 证明，携带初始 provider Bearer 的请求，恰好构成从第一跳开始连续同源的那一段。这里的源取 URL 解析后的协议、主机名和有效端口。第一次离开这个源后，即使同一次 Fetch 又跳回原地址，也不会恢复凭据。另一次 GET 重连或 POST 可以重新读取 provider，本次 DELETE 使用已有的令牌缓存。[逐跳来源定理](PiMcpRedirect.lean)

`outside_observations_independent` 比较两次执行。在请求方法、正文、起始地址和已受理的重定向回复一致时，替换合法的 provider 令牌会保持所有外源分派的地址、方法、正文和 Authorization 头相同。定理单独量化回复序列；服务器可以因收到不同令牌而返回不同回复。同源允许改变路径。观察边界是 Fetch 向 dispatcher 的分派，URL/Location 的解析结果是输入；静态头、TLS 对端、代理转发和服务端持有的数据另计。

LemmaScript 提取三种请求方法，复用已从固定 Undici 源码提取的状态码、方法改写规则和重定向上限。差分从真实的全局文件与受信项目的启用设置出发，执行原装连接、传输和 Undici Fetch，由禁用外网的 MockAgent 在 dispatcher 记录各跳。90 条链覆盖两种令牌、三种命令、五种重定向状态、相对地址、默认端口等价、主机或端口或协议变化、跳回原源及超出上限；226 项 Lean 对照检查逐跳结果、凭据接收顺序以及 45 组替换令牌的双执行结果。[固定源码差分](pi-mcp-redirect-compare.cjs)

### Pi 独立 MCP OAuth 的文件隔离与令牌来源（D1、D3）

Pi 为使用 MCP 自身 OAuth 的 HTTP 连接打开 agent 目录下的 mcp-auth.json。命名键包含规范化的 MCP 命名空间和完整 URL.href，旧版本使用单独的 URL 字符串。服务器名中的连字符会转成下划线，因此账户隔离以最终键区分。纯查看 tokens 按空值回退到旧键；连接 load 按 JavaScript 真值选择是否将旧记录移动到命名键；remove 按字段是否存在选择删除，优先删除命名键。两个键同时存在时，一次成功删除可以留下旧记录。[操作语义](PiMcpOAuthStore.lean)

对任意成功串行化的文件调用，`http_history_claim_bound` 证明一个旧 URL 的记录最多被迁移一次。保存总是写命名键，同一段历史无法重新创建已经删除的旧 URL 键。`named_account_isolation` 比较两段执行：本账户从相同的命名记录开始，旧键已不存在，本账户的操作顺序一致。两边其他命名账户可以有不同的内容、不同的读写次数和顺序，甚至共享同一个旧 URL。只要它们的操作不触及本账户的命名键且不向旧键保存，本账户在每一步看到的结果以及是否提交新文件内容均相同。结论以锁成功串行化和写回成功为前提，外部直接改写文件是单独的输入。

请求前如果记录仍在提前刷新窗口之外，或者没有可用的 refresh_token，连接直接采用首次读取的 access_token。进入提前刷新分支后，若本次调用取得刷新锁，回调会再次读文件。`proactive_origin` 证明只有锁内访问令牌与初读值相同、锁内仍有刷新凭据时，才进入刷新交换函数。另一次调用已在刷新时，本次调用可以只等待它。即使刷新失败，连接也重新从文件读取。另一写入者在此期间更新或删除记录，会影响这次请求能取得的值。`oauth_hop_source` 把这两种读取接到 GET、POST 的 Fetch 重定向模型。每一跳携带的该 OAuth Bearer 都来自实际选中的文件快照和记录，接收方与连接 URL 同源。这里从已选择 MCP OAuth 的连接开始，凭据字段按 OAuth 类型解释，状态文件按已完成 JSON 解析的普通值建模。非数字过期字段的 JS 数值转换及 URL 序列化是宿主输入。授权服务器如何发放刷新结果、锁失效后的竞争和断电后的文件内容仍需独立验证。

LemmaScript 提取了命名键模板、迁移和删除分支、刷新窗口及时机判断。差分执行临时文件上的原版存储类、同步文件锁与刷新锁、MCP 连接、token 回调和 HTTP 头部构造。76 组文件历史含 236 次操作，另有 4 对交错日程和 17 次连接取令牌，共 849 项 Lean 对照。令牌交换和网络接收使用受控替身。[提取器](extract-pi-mcp-oauth-store.cjs) · [文件和连接差分](pi-mcp-store-compare.cjs)


### Pi 内置 MCP 刷新响应如何成为下一次请求的凭据（D1、D3）

一次 token POST 收到响应后，Pi 先检查 JSON 是否含字符串类型的 OAuth 错误，再检查 HTTP 成功状态和令牌字段。正常返回须含非空的 access_token 和 token_type。refresh_token 缺失、为 null 或为空字符串时保留本次交换实际提交的刷新令牌。scope 缺失时沿用本次 grant 的非空 scope。授权服务器返回的新 access_token 始终取自本次响应。未通过准入的响应不会触发本次尝试的 saveTokens；authorizeMcp 在外层还可能清理凭据并重试。定理对这两种写入有不同的作用范围。[响应准入与字段来源](PiMcpRefresh.lean)

保存前，provider 重新读取该账户。已有行的 serverUrl 与连接的完整 URL 不同，就从只有本 URL 的记录开始写入。相同时保留其余状态，并替换整个 tokens 和过期时间。旧格式记录仍经过文件存储的迁移路径。保存成功后，即使其他键在最终重读前改变，只要刚写入的命名记录保持不变，提前刷新路径返回的 access_token 就等于本次响应里的值。时钟和文件快照是输入。模型计算二进制浮点毫秒时刻及 JSON 文件值，非数字 expires_in 的 JS Number 转换依赖宿主。证明起于本次交换的响应，授权端身份、发现和失败后外层重试各自需要证据。

LemmaScript 从固定源码投影可选字段缺失、必填字符串、错误响应和 scope 回退条件。113 个响应场景调用原版 runFlow、HTTP 响应解析、provider 和文件存储，另有 3 条路径从连接用的 token() 入口经过真实刷新锁、refreshStoredTokens 和 authorizeMcp。独立 Fetch 替身提供合成响应，不访问网络。锁内只有 refresh_token 改变时，原版实现发出新的刷新值；access_token 已改变时，跳过交换并返回新访问令牌。共 286 项源码与 Lean 对照。[源码投影](extract-pi-mcp-refresh.cjs) · [差分验证](pi-mcp-refresh-compare.cjs)

### Pi 内置 MCP 刷新被拒后的凭据清理与重试（D1、D3）

令牌端点拒绝客户端时，固定版本的 authorizeMcp 根据错误码决定是否再运行一次 runFlow。提前刷新遇到 invalid_client 或 unauthorized_client，会比较第一次使用的客户端 ID 与处理错误时重读的 ID。配置指定了客户端时，两次读取都优先使用配置值。ID 不同就直接重试；ID 相同则按 client、tokens、discovery 的顺序分别清理后再试。两次 ID 都缺失也通过这个相等检查。invalid_grant 直接清理 tokens 和 tokensExpireAt。它没有比较文件里的刷新令牌和刚才提交的值，因而定理无法保证同名记录里刚换上的令牌幸存。[错误分支与定理](PiMcpRecovery.lean)

三次清理各自读取记录并保存，中途保存失败只留下此前已完成的清理，本次不会重试。对每次成功保存，所有删掉与保留的字段都由清理类型和加载时有效的同 URL 记录决定；其他存储键保留保存时的值。provider 会忽略 URL 不匹配的旧行。这解释了在提前刷新路径上保留待登录的 codeVerifier、oauthState 的准确含义：清理会保留加载时该 URL 记录中的这两个字段，检查客户端 ID 与后续写回之间没有跨操作的原子比较。底层 load 仍可能迁移旧 URL 键，文件的 load 和 save 各自加锁。

重试重新取得客户端、再读取令牌。如果刚清掉的命名记录直到重读取令牌时仍未变，即便别的账户已经变化，重试也无法发出旧 grant。如果同名记录在此期间又被更新，到达 token POST 时发送的是这次读取的 refresh_token。重试失败直接交回调用者。一次 authorizeMcp 最多调用两次 runFlow；发现服务或刷新服务自身的 HTTP 次数另计。结论以原装 refreshOnly 路径、类型正确的客户端与令牌字段为范围，发现和构造请求成功是发送定理的前提。

差分调用固定源码的 authorizeMcp、runFlow、McpOAuthProvider 和临时文件存储。44 组场景包含配置优先、客户端更换、令牌更换、仅使用客户端元数据文档、分步清理失败、两次读取之间出现新写入和第二次端点拒绝。观测到 52 次成功清理、29 次重试，其中 12 次实际发出刷新 POST，共 324 项 Lean 对照。发现服务的返回值和 token POST 响应由本地替身提供。[源码投影](extract-pi-mcp-recovery.cjs) · [运行对照](pi-mcp-recovery-compare.cjs)

### Pi 内置 MCP 从服务发现到刷新请求的接收方（D1）

无显式授权端元数据设置、无缓存时，Pi 先读受保护资源的元数据，再取授权服务器名单的首项。没有可用名单时，使用 MCP 服务的源根地址。Pi 按顺序查询 well-known 地址。对 HTTP 4xx 或 502 继续查下一项；成功解析文档后，要求其 issuer 与预期字符串各去掉一个末尾斜杠后相等。候选全部返回可跳过的状态时，令牌端点才回退到 issuer 源的 /token。issuer 不匹配、文档解析失败及其他授权端发现错误会终止这次尝试。定理给出实际贡献 token_endpoint 的文档及其请求地址。显式设置会取代缓存，使用指定文档自己声明的 issuer。已有完整缓存时直接复用其内容。[发现来源和缓存定理](PiMcpDiscovery.lean)

如果取得了受保护资源文档，发起令牌请求前要求其 resource 与 MCP 服务同源，且按末尾斜杠对齐后，其路径是服务路径的前缀。表单中的 resource 保留文档给出的原字符串。这个检查约束的是令牌用途。接收令牌 POST 的服务由 token_endpoint 或回退地址指定。对实际 HTTP 分派，初始端点须为 HTTPS 或解析出的本地回环主机。重试取出的 refresh_token 可以追溯到同一服务器命名键和 URL 下本次读取的记录。对任意固定的接收方策略，Lean 证明所有携带该表单的分派都获准，当且仅当该次 Fetch 中仍保留 POST 正文的每个接收地址都在策略内。此定理量化这份授权策略；它是否由部署授予，还需独立证据。

LemmaScript 翻译状态码分类、协议和回环判断、发现及回退路径、刷新表单字段和请求方法。URL 解析结果、元数据 JSON 解析器的输出、客户端认证方式及重定向的已受理目标是模型输入。比较程序运行固定版本的解析器、发现流程、授权流程、原装内存 provider 与锁定版本的 Undici Fetch。禁用真实网络的 dispatcher 检查每个发现 GET、解析后的元数据、含凭据的首个 POST 和各跳的方法、目标、认证头及表单字节。65 组场景分别使用两种合成凭据，共观测 296 次发现 GET、80 次初始刷新 POST、86 次令牌传输分派，520 项 Lean 对照。覆盖动态发现、显式设置、缓存、错误回退、资源路径校验、回环端点及同源重定向。DNS、代理、TLS 对端和授权服务器内部行为位于分派边界之外。[源码提取](extract-pi-mcp-discovery.cjs) · [差分程序](pi-mcp-discovery-compare.cjs)

### Pi 内置 MCP 刷新请求中的客户端密钥（D1、D2）

Pi 在读取客户端信息时优先使用配置中的非空客户端 ID，其次使用同一服务器的存储记录。两者都不存在时，可以使用已经通过校验的客户端元数据文档 URL 作为公共客户端 ID。运行时还会另读一次令牌。两次文件快照可以不同。对一次实际发生的请求，定理将客户端、刷新令牌、resource 和令牌端点分别追溯到各自的选择。服务发现模型保留授权服务器声明的 token_endpoint_auth_methods_supported，原有分派对照现在直接使用源码投影选出的认证方式。[请求来源定理](PiMcpClientAuth.lean)

客户端声明的认证方式在 Pi 识别且服务端兼容时优先。没有适用声明时，Pi 根据服务器的方式列表和客户端是否有非空密钥选择分支。Basic 要求有密钥，按 UTF-8 编码客户端 ID、冒号和密钥，转成 Base64 后写入 Authorization。client_secret_post 在表单中提供客户端 ID，有非空密钥时也提供 client_secret。none 只提供客户端 ID。服务端方式列表参与选择，包含未知方式的列表也经过固定源码的回退规则。

替换客户端密钥时，固定 ID、密钥有无、客户端声明、服务端方式列表、刷新令牌、端点和已受理的重定向响应。若部署允许所有实际保留 Basic 头的地址接收密钥，或在表单认证时允许所有实际保留表单的地址接收密钥，则所有未获准地址看到的请求序列、方法、目标、认证头和表单正文完全相同。Basic 所需的地址集合是起始连续同源的分派；表单的地址集合由 Fetch 的方法与正文改写决定。对于 none，替换客户端密钥后连首个请求的内容也相同。策略是否由部署实际授予需另有证据。[客户端密钥替换定理](PiMcpClientAuth.lean)

从服务发现完成、即将读取客户端信息时开始，`named_refresh_isolated` 比较两次运行。两边的其他账号可以执行不同数量、不同顺序的存储事务，也可以持有不同的秘密。本账号已有相同的命名记录且该记录按 JavaScript 判断为真时，其他事务即使迁移或删除共用的旧 URL 键，只要其存储键不涉及本账号命名键，本次发出的请求序列就相同。定理比较每一跳的目的地址、方法、认证头和表单正文，也包括没有发出请求的分支。`disjoint_refresh_isolated` 进一步覆盖首次加载会迁移旧记录的情形，此时要求本账号命名键与旧键的初值分别相同，其他事务与这两个键均不相交。两条定理固定发现结果、已验证的客户端文档、配置、URL 解析和重定向回复，以各次文件操作成功串行完成为前提。跨进程的文件锁实现仍属环境假设。[文件读取到刷新请求的隔离定理](PiMcpClientAuth.lean)

LemmaScript 翻译认证方式的优先级、回退和 Basic 头前缀；Lean 复用已有的 UTF-8、Base64、表单编码和 Fetch 模型。240 种源码选择覆盖声明缺失、未知、服务端列表顺序、重复值、空密钥和 Unicode。10 种在 Fetch 前拒绝。另有 44 次真实临时文件上的授权流程、8 次从旧凭据文件开始的读取与请求序列，以及 6 条禁用外网的 Undici 重定向历史。差分检查对照配置客户端跳过迁移、文件客户端触发迁移时的两个键，也比较其他账号交错操作前后发出的请求。三种认证方式各替换一次合成密钥，比较未获准地址的完整分派，每组都有可观察请求。共 602 项客户端认证对照。边界是原装、无自定义认证回调的 HTTP 刷新流程，客户端和令牌字段按其声明类型解释，字符串取 Web IDL 标量文本，元数据文档验证结果、URL 解析、TLS 与外部服务仍有各自的边界。[源码投影](extract-pi-mcp-client-auth.cjs) · [差分验证](pi-mcp-client-auth-compare.cjs)

### Pi 终端恢复命令（D2、P1）

命令行解析器决定哪些参数属于同一个选项。源码提取器读取白名单与解析分支中的选项名，LemmaScript 翻译白名单判断和分支分类。Lean 对原始字符串列表递归，证明改写所有已消费的 API key 值保留完整的恢复参数序列。终端模型复用 UTF-8 和 Base64 编码，比较缓存、重发、清除、协议长度检查以及调用写接口时的完整字符串。固定相同的基础会话参数、目录比较结果和发送者。SHA-256 作为确定函数参数，差分时用 Node 计算；会话文件可用性和终端接收后的行为属于宿主边界。[源码提取](pi-resume-source.cjs) · [源码与 Lean 对照](pi-resume-compare.cjs)

固定 Pi 版本的对照包括 364 组命令行、48 组会话恢复基础参数和 19 条各含 9 次动作的终端序列。会话参数使用原版 `getResumeArgs`，分别覆盖会话文件缺失、外部文件、自定义会话目录及 agent 目录。终端序列单独控制基础参数，以便触发协议边界；对照读取原版写接口的实参。每次出现的密钥可独立改写，即使两处旧值相同。

### Pi 终端令牌与子进程环境（D2、D3）

`same_after_take` 允许两次启动中的令牌值、键的位置及有无都不同。取走令牌后，其他键的顺序和值完全相同。对后续公开的环境更新、再次取令牌和启动序列，`child_envs_independent` 比较传给各个子进程的完整环境；`all_children_without_token` 另外证明在没有重新赋值的条件下该键始终缺席。直接使用本地 shell 后端时会更新 PATH。原装 Bash 工具还重建五个会话字段，`tool_child_session_field` 把 spawn 入口处每个字段的查询结果连到当前会话。编辑器沿用父环境。范围是普通 POSIX 环境、ASCII 变量名、非数组索引名更新，固定公开的宿主结果和参数。模块加载期、第三方启动钩子及外部程序启动后的环境操作在范围之外。[Lean 模型与定理](PiChildEnv.lean)

提取器从固定 TypeScript 的读、删除、写入与传输分支取得键名和判断，经 LemmaScript 翻译为 Lean。对象枚举、删除、复制及路径拼接手译。16 条启动历史覆盖普通与离线两条启动分支。离线分支写入的两个环境变量从上游赋值语句提取，已证明执行这两次写入后，任意后续受检子进程仍然读不到令牌。对照运行上游 main 至认证子命令分派边界，对照 288 次真实 spawn 调用入口的环境。8 次把上游构造的环境交给独立 Node 进程读取。另有 4 次在隔离的父进程中使用原版取令牌和外部编辑器函数，启动只读验证环境的替身编辑器，对照操作系统实际继承的结果。[源码提取](pi-child-env-source.cjs) · [差分验证](pi-child-env-compare.cjs)

### Pi 运行时凭据覆盖（D1、D3）

CLI 读取非空的 `parsed.apiKey` 与所选模型。没有模型时生成诊断，有模型时对其提供者调用设置方法。源码投影保留这个条件树，LemmaScript 翻译条件以及覆盖值的非空判断。Lean 按原始字符串匹配提供者，手译 Map 写入、删除及备存读取分支。尚未进入提供者队列回调的操作不会改表。已进入的设置或移除先改内存，随后同步失败仍保留这次变更。直接删除凭据则先等待备存删除成功。运行时空串会让读取回落到备存；备存读已开始后，读取返回该次备存结果。[投影](pi-overlay-source.cjs) · [模型与定理](PiRuntimeOverlay.lean)

`last_committed_write` 从历史中定位某提供者最后一次生效的变更。`foreign_op_ignored` 根据调用指定的提供者排除无关操作。`other_providers_preserve_fetch` 比较其他提供者可以完全不同的两段历史。`cli_key_to_fetch` 将 CLI 的一次设置、读时历史和默认 DeepSeek SDK、Fetch 的既有定理串起来。结论允许读之前对其他提供者任意操作；读到凭据后的重试和跳转沿用该请求取得的值。模型以相关回调实际进入、修改和读取的顺序为输入，公开请求体、目录选择、外部返回和重试条件固定。

差分执行固定源码中的 CLI 分支、ModelRuntime 队列、运行时凭据及请求准备器。16 段历史分别配四种备存结果，检查备存读取、实际授权材料和 SDK 构造的请求。取消排队任务、暂挂的备存读取以及等待删除期间重新设置密钥另行交错对照。重定向检查分别从备存和 CLI 运行时密钥开始，使用禁止外网的原版 Fetch 和 SDK。[凭据与交错对照](pi-overlay-compare.cjs) · [首次发送与重试](pi-deepseek-compare.cjs) · [重定向](pi-redirect-compare.cjs)

### Pi 单次请求的认证选项（D1、D2）

`resolveProviderAuthWithSignal` 在请求带有 API key 时直接调用提供者解析器。内置 DeepSeek 解析器接受非空凭据；只有需要环境值时才读取 `DEEPSEEK_API_KEY`。请求环境中的空串会回落到宿主环境。随后 `prepareRequest` 优先取请求中的已定义值，包括空串。没有独立认证头时，适配器要求最终 key 非空。`empty_explicit_never_sent` 证明了从这些不同判断得到的实际发送结果。`inherited_requests` 把未传请求级 key 的路径归约到已有的运行时凭据和 SDK 重试模型。`external_hops_independent` 比较两次成功构造请求后其他源的完整已建模观察，保留 Authorization 字段。[源码投影](pi-request-key-source.cjs) · [组合定理](PiRequestKey.lean)

148 组输入对照是否进入凭据服务、是否读过备存、是否访问宿主环境、解析结果、交给适配器的 key 及发送序列。覆盖请求级 key 缺失、显式空串、非空、空白和不能编码为 HTTP 头的值，搭配运行时覆盖、备存类型错误、读失败和两级环境值。另以显式请求 key 重跑原版 SDK 和禁止外网的 Fetch 重定向对照，单独读取其他源实际收到的字段。请求体中的公开参数、目录、调度和外部响应固定，未建模的自定义认证头、地址及扩展回调不在该定理的量化范围内。[凭据与发送对照](pi-request-key-compare.cjs) · [重定向对照](pi-redirect-compare.cjs)

### Pi Anthropic 联邦断言的来源和接收方

源码投影读取 Pi 的 provider 名称检查、可识别的认证头、三个必需的环境字段，以及锁定 SDK 的 POST 方法、路径、grant type 和 JWT 长度上限。LemmaScript 翻译分支谓词。Lean 补充环境查找、UTF-8 解码后字符串的 trim、UTF-16 长度、JSON 正文字段顺序、SDK 对 Authorization 的覆盖及 Fetch 重定向语义。文件读数和已接受的重定向位置是宿主输入。配置以 Pi 准备好的请求参数为起点，调用者提供自定义 client 的路径另计。[源码投影](pi-federation-source.cjs) · [证明](PiFederation.lean)

差分使用固定 Pi 方法构造真实 SDK 客户端，在临时目录读取合成身份文件。进程内 Fetch 返回测试令牌，逐项比较配置、首次 POST 的目的地与实际 JSON 正文，以及 Messages 请求的授权头。17 组场景包含文件缺失、只有空白的文件、环境分层、三种认证头、已有 API key、空白或 null 头及含非 BMP 字符的长度边界。长正文两例比较接收与拒绝并核对发送断言；较短输入逐字比较序列化正文。测试不访问真实凭据或服务。[源码差分](pi-federation-compare.cjs)

### Pi Anthropic 联邦客户端复用与访问令牌刷新（D1、D3）

`key_eq_iff` 证明 Pi 对基本 URL 和固定形状联邦配置执行 JSON.stringify 后，比较相等恰好意味着基本 URL 和所有配置字段相等。对 Unicode 标量字符串，编码中的结束引号与任意输入字符的编码可区分，两个连续 JSON 字符串的边界不能互相吞并。字段顺序来自固定源码，可选属性值 undefined 被省略。`retained_iff` 把这个条件推广到任意长的客户端构造历史，Fetch 的函数对象用身份编号表示。结论从成功构造并持有客户端的调用开始。[字符串边界](JsonStringBoundary.lean) · [缓存键和构造历史](FederationClient.lean)

SDK 允许多次调用等待同一刷新。非强制请求可以加入未完成的 Promise，显式失效后的首次读取强制发起刷新。后台刷新失败时，错误回调记录的时间用于下一次退避判断。模型把读到的剩余时间及距上次错误的时间作为输入；对有限的 JavaScript 剩余秒数取上整后，与 30 和 120 的严格比较保持一致。模型分别记录仍在运行的刷新和当前可加入的 Promise，以保留源码的回调完成顺序。成功回调可以写缓存，失败回调保留已有值；两者都会清空当前 pending 槽。[缓存返回与实例隔离](FederationTokenCache.lean)

离线对照使用锁定的 Pi 客户端和 SDK 缓存，在本地 Fetch 捕获真实身份交换与 Messages 请求。覆盖保持配置、更换文件或工作区、替换 Fetch 函数、配置切回、旧客户端继续使用、同路径轮换文件内容。另一组测试控制 SDK 的时钟与 Promise 完成时刻，逐步核对立即返回或等待、实际发起的刷新、缓存内容、强制标志和等待句柄，并逐项比较等待方在对应 Promise 结算前后的返回值。174 项差分同时核对成功、失败、仍在等待和当前缓存这几种情况。已证明等待结果来自该 Promise 的第一次有效结算。[源码提取](pi-federation-cache-source.cjs) · [调度与文件差分](pi-federation-cache-compare.cjs)

### Pi 联邦 Messages 请求收到 HTTP 401 后的凭据来源

`http401_retry_iff` 给出外层重试的响应头与预算条件，`attempts_bound` 限制可观察的失败前缀长度。`rejected_dispatch_origin` 从 SDK 清除缓存后的首次读取，追到强制刷新 Promise 的成功结算、Messages 实际构造的 Bearer 头和 Fetch 逐跳接收方。支持同一缓存中先前刷新的任意结算顺序。其他认证状态的事件按实例归属过滤。如果有多个共享客户端，首次读取由调度决定。`late_401_after_switch` 将旧请求的拒绝定位到实际发送方，证明发生身份切换后它无法改变新客户端在任意后续相同事件序列下的缓存。这个性质不要求身份服务每次返回不同的令牌字符串。[模型和定理](FederationRejection.lean)

检查器从 Pi 的发送闭包、外层重试和锁定 SDK 抽取判断，使用 LemmaScript 生成 Lean，再执行原装发送闭包、联邦 SDK 与离线 Fetch。对照覆盖普通 401、预算耗尽、显式允许或禁止重试、交错抵达的 401 和跨源后返回原源的跳转。模型中的正常重试要求回调和等待正常完成，重定向回复已通过 Fetch 的其他准入检查。[源码投影](pi-federation-cache-source.cjs) · [运行对照](pi-federation-rejection-compare.cjs)

### DSH 本地编辑的审批范围和发布回执

`one_per_registration` 从任意审批历史和获准调用调度证明，成功发布的编辑回执在登记 ID 和代数上无重复。`publication_origin` 将执行、解析后的路径、版本检查及本次读到的文本绑定到同一份冻结实参。`disk_content_origin` 把读入边界降到字节，覆盖严格 UTF-8、NUL 拒绝、首个 BOM 移除、首 4,096 个 UTF-16 码元内的换行计数，以及写回时恢复存储风格。`same_display_different_scope` 刻画审批请求和预览卡对替换范围的可见性。文件版本取自宿主的实际采样。回执统计宿主返回成功的目标发布调用，不要求随后的读回或结果构造成功。[编辑定理](ApprovedEdit.lean) · [执行次数与调度](ApprovalEffects.lean)

差分从原装审批服务、网关回复、批调度和执行包装进入注册的 edit 工具，调用沙箱检查和本地文件后端。使用 POSIX 临时目录，比较提交的路径、存储正文、审批登记代数和最终读回内容。覆盖并发等待、重复回复、重连、ID 复用、调度换序、拒绝、取消、多匹配和过期版本。额外对照在原装读入函数上检查 BOM、无效字节、换行采样边界及跨边界的代理对。[文件差分](approved-edit-disk.cjs) · [字节差分](approved-edit-input.cjs)

### DSH 的审批卡和轨迹分别显示哪次调用

`detail_origin` 给出审批卡从当前聊天根节点中选取命令的顺序；选中一个根后，即使缺少命令也不会改读下一个。`inspector_origin` 分别刻画按调用 ID 首次定位、按记录键重新选择及按索引应用流式更新。`stable_identity` 给出重排后仍选中同一记录的条件。`click_origin` 证明同一待审批对象由抵达它的第一个终结动作结算。`multiple_matches_visible` 把成功发布、多处匹配及选中记录中的布尔值连在一起。定理显式要求记录参数解析出的范围和获批参数一致。[Lean 定理](ApprovalDisplay.lean)

检查器固定 TypeScript 与 TSX 源码摘要，抽取选择条件和记录键片段交给 LemmaScript。跨组件列表遍历、JSON 读取和待审批对象的结算另行翻译。89 项差分断言覆盖聊天行的展开与检查按钮、重复 ID、焦点切换后的重排、流式覆盖、答复归属及字段缺省。两次临时文件运行经过固定源码的批调度和原生 edit，分别比较同一文件在关闭及开启全部替换时的组件显示和落盘结果。UI 对照执行组件与事件处理函数，观测 JSON 树的字段标签及布尔叶节点。浏览器绘制和用户的实际阅读行为超出这项对照。[源码抽取](approval-display-source.cjs) · [组件和文件差分](approval-display-compare.cjs)

聊天中的编辑行使用调用参数生成差异卡。原装的根 edit 已到 start 阶段、参数足以生成差异卡、组件收到检查回调时，展开这行会出现检查按钮。点击传出的值是这行的调用 ID。`running_edit_focus` 与 `preparing_row_focus` 描述对应的展开条件。两次临时文件样本均在实际编辑尚待审批时执行这个按钮的处理函数，用它返回的 ID 定位轨迹；同 ID 下仍按轨迹选择规则取记录。[聊天行与检查器](ApprovalDisplay.lean)

### DSH 从助手消息到已审批编辑的两条参数路径

在成功取得模型回复的分支，Agent.step 从最终消息中按顺序选出工具块，先检查同一批的调用 ID，再登记消息。达到 token 上限可以留下最终消息而不提交工具批次。`submitted_iff` 给出实际提交的条件。`final_message_inputs` 证明批调度与轨迹布局分别过滤同一份消息时，每个工具序号对应同一个 ID 和原始参数文本。若布局里已有这个 ID，独立的运行中工具行会被跳过。工具 ID 的唯一性以一条获接纳的最终消息为范围。[消息、批次与轨迹定理](BatchEditDisplay.lean)

`final_message_published` 把消息内的序号、批输入的 JSON 解析、该次登记的编辑参数和文件发布连起来。在选中该记录且其索引未被流式覆盖时，若成功编辑的文件有多个匹配，检查器的替换范围为真。独立运行行的 `published_scope_from_batch` 显式区分规划读取与开始记录读取，要求两次读取的原文和 ID 相同。`frozen_edit_fields` 对任意顺序的字符串或布尔字段证明，成功复制后，每个键都保留复制时读到的值或缺省；以后改动原对象也保持这个结果。JSON 解析是宿主接口。执行定理仍要求已登记的快照对应所选批输入，多条历史记录共享 ID 时须满足实际的选择条件。[Lean 模型](BatchEditDisplay.lean)

114 项差分断言覆盖批输入、冻结字段、消息来源和调度。对照执行固定版本 Agent.step 中从最终消息过滤到提交批次的代码段、原装批执行器、createExecution、对象复制、轨迹节点及布局。涵盖重复 ID、同一消息的多个工具块、达到 token 上限、空或格式错误的参数、字段缺省及显式布尔值。两次临时文件编辑还把审批前真实按钮读到的最终消息字段与执行结果对照。原有 89 项组件与文件断言一起运行。会话和宿主回调由夹具提供。[差分入口](approval-display-compare.cjs) · [源码投影](approval-display-source.cjs)

### DSH 轨迹里的工具结果属于哪次执行

`assistant_output_origin` 从轨迹助手行选中的结果序号及负载，追溯到同一会话中更早的开始记录，给出那次调用的工具名、公开 ID 和原始参数。证明复用了批调度日志的 `journal_origin`。它先按加载的事件位置建立工具上下文，再让快照中同 ID 的最后一个结果进入当前行。仅加载到结果的窗口也在范围内。`same_occurrence_iff` 给出核对某个指定开始序号的充要条件；`history_prefix` 说明固定快照的后缀已经选中结果时，向布局补入更老的节点会保留这次选择。重新组装快照可能改变节点本身。[轨迹与会话来源定理](TrajectoryResultOrigin.lean)

上下文投影保留结果负载的来源。正在运行的根调用遇到关闭边界时，界面可以生成“已中断”结果。此路径的序号由结束序号减去 0.8 计算。Lean 按生成路径区分中断标记和真实的结果事件；序号的浮点实现留在 JavaScript 边界。助手工具行按当前快照的公开 ID 索引结果，真实结果的来源序号则保存在 Session 的 `sourceEventSeqs`。两行若共享公开 ID 且预期的开始位置不同，单次布局中按 ID 选出的结果至多能认证其中一个开始位置。[定理与范围](TrajectoryResultOrigin.lean)

276 项差分断言中，132 项比较内存 Session、原装批调度、会话组装器、位置索引、轨迹定义、快照和布局，另有 144 项比较中断边界选择。样本覆盖实时追加、重新加载、只加载到结果、工具正常返回或报错、调用仍在运行、步骤先关闭及仅轮次关闭。LemmaScript 翻译结果类型与位置分支。宿主提供时钟、翻译标签和工具返回值。定理覆盖根工具，嵌套 PTC 子调用另有数据结构。[源码投影](trajectory-origin-source.cjs) · [会话与组件对照](trajectory-origin-compare.cjs)

### DSH 权限守卫在扫描中登记或撤销（P1）

`checkGuards` 先取全局层和当时存在的祖先、本层引用，再按登记顺序遍历每个表。一个回调返回后，同表中刚追加的守卫可能被遍历。若表已清空，旧迭代器与新表分开。作用域的最后一个守卫撤销时，该层也会被移除。即使扫描尚未走到该层，此后在同一作用域重新登记也会创建新的层对象。两个清理条件均从上游 AST 提取并交给 LemmaScript。Lean 手工描述原生 Map 迭代、Symbol 登记身份和同步回调的操作顺序。[源码投影](extract-dispatch-guards.cjs)

`entry_accounts_for_registration` 把扫描接入已有的审批、准备和原生工具体进入定理。对扫描开始时已登记的每个身份，工具体一旦进入，该身份要么被检查且返回放行，要么有实际调用的回调请求撤销它。未被调用的回调及未消费的调度后缀均不能提供撤销证据。`stopped_excludes_body` 覆盖守卫拒绝、抛错以及有限调度尚未完成的情况。前提包括同步回调按顺序返回或抛错，登记和撤销通过该注册表、成功建立的 effect 或其有效句柄进行。开始时的作用域链、表内容及回调行为分别作为输入；无限追加时的终止性独立于此安全结论。[定理](LiveGuards.lean)

374 组离线对照运行固定版本的 `guard`、Cordis effect、作用域注册表、`checkGuards`、`prepare` 和 `dispatch`。Lean 对照每个被调用的登记身份、先后次序、扫描结果和原生测试工具是否进入。用例包含删除后重新登记、不同层的变更、重复撤销、已有空洞、空字符串拒绝和抛错。有限输入耗尽由测试夹具单独标记。[源码运行对照](live-guards-compare.cjs)

### Pi 原装 Bash 的调用授权和本地进程请求（P1）

固定默认本地后端，未安装自定义 operations 或 spawnHook。普通模型调用要求工具已请求、可激活且选中注册表中的原装 Bash 定义；嵌套调用遵循同一注册表的可调用曝光条件。`spawn_authority` 把该次调用 ID、校验返回的参数对象、最终钩子决定及本地启动条件连到一个 Node 进程请求。`veto_excludes_spawn` 对串行、并行和直接路径均成立。工作目录优先取执行上下文的非空目录；命令取工具入口解构参数时的字段值。钩子可持有并修改同一对象，因此原始模型文本与交付命令的相等性需要额外前提。对同次 AgentSession 构建的默认定义和包装器，定义与 runner 均捕获该会话目录。实际上下文的 cwd getter 先检查 runner 活性。若成功提交进程请求，目录等于该会话目录；读取时已失效的上下文无法走到这一提交点。

投影从固定源码提取命令拼接、目录选择、传输分支，并将启动前的超时、取消、shell 配置解析和目录存在性检查按 AST 顺序交给 Lean。Node 启动请求区分 argv 追加命令、环境变量覆盖和管道。管道写入另外要求子进程与输入流已就绪。shell 配置解析的结果、主机对目录检查的答复、参数校验结果和宿主运行时语义是证明输入。此处未证明可执行文件的磁盘身份、shell 内执行程序的行为或对文件和网络的 OS 授权。[定理](PiShellAuthority.lean) · [提取器](pi-shell-permission-source.cjs)

228 组对照执行固定 Pi 源码的工具加载、调用准备、校验、钩子和本地后端，在 Node 启动边界记录到 96 次请求。420 项 Lean 断言对照启动请求、标准输入命令和会话目录；录制的管道写入另逐次与源命令比较。测试使用原装校验器、Bash 输入 schema 的 JSON 表示、可控的配置和目录探测，以及记录参数的 spawn 替身。[源码运行对照](pi-shell-permission-compare.cjs)

### DSH 的定时任务工具怎样使用调用者身份（P1）

默认 Web 的 standard、cordis 和 ptc 预设挂载四个 Schedule 工具。普通模型批次的 ID 必须互异。在批次位置的工具名保持到注册表查找的条件下，直接交付定时任务请求的根执行器为 native。PTC 的顶层只接受 run_code，其嵌套调用单独检查本次准入。四个工具进入 Host 服务均要求调用者存在，运行时和已验证的会话头两种委托深度均为零，非法运行时深度在服务调用前抛错。create/edit 传递本次执行的会话 ID 和信号。list/view 查询 Host 任务，接口按分页条件或任务 ID 读取。创建和修改须有用户明确请求是系统提示中的要求，当前定理将通用策略和审批结果作为输入。[调用及记录变更证明](ScheduleAuthority.lean)

创建 this_session 任务时，首次解析和排队后再次验证的目标均为调用者的会话。验证时已归档的具名会话会被拒绝；存在活跃 agent 时检查其委托深度，否则依赖持久化头部。new_once 采用本次分配的会话 ID，缺少该会话记录时须有创建服务。tasks.put 的键来自本次任务 ID；相关会话列表记录调用者，以及适用时的目标。编辑和删除使用请求中的任务 ID，按提供的版本核对队列中读到的当前行。证据止于任务表接口调用。定时器以后是否投递消息、存储是否在掉电后保留记录，需要另行证明。[创建与目标验证](ScheduleTargets.lean)

对照运行原版工具注册、原生执行管线的 prepare/dispatch、委托深度判定、任务服务的创建和编辑方法。工具查找、已解码的执行帧、审批答复、持久化表、记录构造和校验等由夹具提供。对照比较 Host 实际收到的请求以及任务表收到的键和目的地，包含审批拒绝、归档、FIFO 等待期间目标变化和写入返回失败。[工具与编辑对照](schedule-authority-compare.cjs) · [创建与目标对照](schedule-targets-compare.cjs)

### Pi 会话构造和四种原装工具的资源授权（P1）

固定版本在同一会话目录构造八个内置工具定义，默认启用 read、bash、edit、write。初始内置注册表的普通工具列表和嵌套可调用列表选中这四个原装定义，顺序一致。加入后续注册时，每个名字取最后一份获准登记。普通调用使用请求取得的列表快照，嵌套调用使用轮到它执行时的列表。两条路径最终拒绝同一次调用时，结果均为未进入。对进入四种原装工具之一的调用，Lean 给出具体工厂、调用 ID、已校验的参数对象、适用的名称权限及该调用向文件或进程接口提交的请求。相同名字由后来的注册提供时，结果保留实际进入的定义，单独标为其他实现。[组合证明](PiStockSession.lean)

read 读取探测后选定且通过可读检查的路径。edit 的访问检查、读取与写入使用入队前选定的路径。write 提交的目标与内容取自同一参数对象；对绝对路径，Node 路径解析器只收到规范化后的绝对路径。Bash 提交程序、参数和会话目录，在标准输入方式下另有命令写入。宿主决定真实文件、进程和账户权限。定理中的字段是工具体读取时的值，异步钩子可修改已有对象。其他注册、恢复所得配置、宿主原语仍有独立的证明义务。[Pi 本地安全模型](https://github.com/earendil-works/pi/blob/cf9b1ba2afff889d676cfe76a87357bf5478f171/packages/coding-agent/docs/security.md)

对照运行固定源码的会话构造、内置工厂表、注册表刷新、包装器、上下文目录 getter、普通串并行调度与嵌套调用。工厂以记录器代替工具体，分别检查构造目录和实参、实际选中的实现以及同名替换。文件及进程操作由各工具原有的独立源码对照检查。源码到投影的对应沿用本目录的信任边界。[会话对照](pi-stock-session-compare.cjs)

### DSH 定时任务读取的资源范围（P1）

对原装工具调用，Lean 刻画 Host 任务表收到枚举或按键读取请求的充要条件。两者都需要同次调用通过策略或审批、守卫及工具体准入，运行时与会话头的委托深度均为零，并且成功打开存储域。list 验证页参数后枚举整张表，随后才按状态过滤并取页；view 从表读取此次参数指定的 ID。普通模型批次另要求实际位置上的工具名保持到查表时。定理观察任务表 API 收到请求时的资源，不推断调用者拥有各行对应的会话。[读取定理](ScheduleReads.lean) · [固定源码对照](schedule-authority-compare.cjs)

### Pi 从会话文件恢复到本次文件或进程请求（P1）

默认启动、没有工具名修饰符时，四种原装工具各自的准入可以继续追到已打开文件的选定祖先分支。该分支没有系统工具变更记录时，使用启动时请求的工具名。分支存在这类记录时，实际选中的原装直接工具必须出现在这条分支工具变更重放后的名称集合中。结论覆盖普通和嵌套调用。恢复提供名称，执行定义和 schema 来自当前注册表，实际使用的参数来自这次调用的校验结果。定理从文件解码后的字符开始，要求分支遍历完成，嵌套调用取分派时的活动集合。之后如有进一步的工具激活或注册变动，应使用相应时刻的表。[文件到资源定理](PiRestoredResources.lean)

对所有登记定义，公共进入定理也给出本次调度的名称许可、定义、校验及最终钩子决定。另有一份只声明 ls 的会话文件，普通与嵌套调用在恢复后都能进入该定义，最终拒绝则阻止进入；这四项对照将其识别为初始四种工具之外的定义。默认启动名单本身不能穷尽恢复后的资源操作。

五份本地 JSONL 文件分别经原装 SessionManager 打开，实际运行恢复方法、工具包装器、调度器和 write 的排队写入逻辑。共二十种允许或最终拒绝的普通及嵌套调用，比较文件接口收到的建目录和写文件请求。测试使用固定的路径解析和内存文件接口观察请求。[源码对照](pi-restored-resource-compare.cjs)

### DSH 默认 Web 预设声明与后台任务取消（P1）

按固定包清单的顺序读取四份预设，展开嵌套 Cordis 分组，并保留每个非分组插件的行路径和父级禁用条件。98 个声明行包含平台、profileContext 和静态禁用的分支。定理给出查询到每个提供者的具体声明来源。Schedule 和后台 jobs 都声明在 standard、cordis、ptc；普通原生批次直接进入原装 Schedule 读取时，可能的预设收窄到 standard、cordis。这个清单覆盖四份预设配置；Host 自身的注册和运行中新增的定义需要单独核对。[预设声明定理](WebPresetAuthority.lean)

在原装 job_kill 的工具体内，非空 job_id 用于读取当前 jobs-local 表，caller 取自此次执行的 agent ID。调用生产者的取消回调要求该行存在、任务尚未终止，并且它没有所有者或其所有者 ID 与调用者相同。无调用者只能取消无主任务。真正调用的是查到的这条记录的回调，reason 来自本次输入。普通批次定理把这个请求接回对应调用位置；解析器选中原装实现、执行时使用该位置的名称和实参属于入口前提。生产者在回调中如何停止系统进程由其自身实现决定。[取消授权](JobAuthority.lean) · [原装方法的 180 项对照](job-authority-compare.cjs)

### Pi 恢复后 ls 的目录资源（P1）

原装 ls 可以从保存的系统工具声明重新启用。普通和嵌套调用都沿用执行时的注册定义与本次已校验的参数。固定源码对目录依次请求存在检查、目录 stat 和 readdir，后一步要求前一步给出相应结果。每个子项的 stat 都使用这个目录与枚举所得名称拼接的路径。子项 stat 失败消耗一次探测，但不消耗成功结果的数量配额。定理从磁盘分支贯穿到请求，区分当前登记由其他同名实现替换的情况。[目录资源定理](PiListAuthority.lean)

路径解析、目录枚举与排序结果、按出现位置采样的 stat 结果以及 JavaScript 换算后的数量上限是宿主输入。契约要求排序保持枚举项；定理观察提交的路径，符号链接最终指向的文件对象由文件系统决定。进入工具体前的最终拒绝阻止该次调用；目录操作启动后的中止通知可先结束外层 Promise，源码中的异步文件操作仍可继续。十八种恢复后普通和嵌套调用对照原装 ls 工具体的文件请求，包含非默认目录、枚举失败、子项失败、数量上限、否决和同名覆盖。[固定源码对照](pi-restored-resource-compare.cjs)
