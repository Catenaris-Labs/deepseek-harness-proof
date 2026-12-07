# 一次权限拒绝能否阻止工具体执行

对 Pi 和 DSH 各证明一个命题。观察对象是调度器为**这一次调用**进入注册工具的 `execute`。同一批里另一次获准调用可以执行。调用开始事件、审批界面、错误结果均可能在工具体没有执行时出现。

| 系统和版本 | 拒绝的来源 | 从决定到工具体的路径 |
|---|---|---|
| [Pi cf9b1ba](https://github.com/earendil-works/pi/blob/cf9b1ba2afff889d676cfe76a87357bf5478f171/packages/agent/src/agent-loop.ts#L708-L779) | `beforeToolCall` 返回 `block: true` | 准备阶段返回 `immediate`。串行路径跳过执行分支，并行路径在把执行任务加入队列前就结束本次迭代，直接调用路径立即返回。三条路径都无法到达这次调用的 `prepared.tool.execute`。 |
| [DSH f8448f25](../../upstream/packages/core/tools/src/pipeline.ts) | 预执行策略给出 `deny`、询问得到的有效决定为 `deny`，或允许后守卫给出拒绝 | `prepare` 给出 `post-result`，异常路径给出 `final-result`。原生批调度的 `startCall` 只对 `dispatch` 分支调用执行管线。因此不会经由 wrapper 进入本次注册的工具体。[批调度源码](../../upstream/packages/core/tools/src/batch.ts) |

[Lean 定理](PermissionProof.lean) 对任意建模的取消、异常及后续调度条件成立。两条允许路径也由 Lean 检查，以确认模型确实允许工具执行。

## P1 整体验收

对固定版本默认部署，设 `e` 为受控入口的一次实际执行，`i` 为发起它的调用实例。正向要求每个 `e` 都能追溯到 `i` 的有效授权，并且该授权覆盖执行时的主体、动作和资源。拒绝方向要求同一个 `i` 得到最终拒绝后，其工具体进入次数为零。公开调用 ID 可复用，不能单独充当实例身份。资源应在最后一个由 harness 控制的交付点观察，例如提交给文件接口的路径或交给进程接口的程序、参数和目录。

| 核对项 | DSH | Pi |
|---|---|---|
| 授权检查与执行是否属于同次调用 | 从批次位置、同一执行对象、审批登记和当前守卫追到工具体。已捕获作用域中的守卫须已放行或在扫描中有撤销操作。[执行器](../security-catalog/ExecutorEntry.lean) · [守卫](../security-catalog/LiveGuards.lean) | 普通调用从请求采用的工具列表取定义，嵌套调用读取当时可调用的列表。准备阶段校验返回的参数对象同时交给前置钩子和工具体。[调用定理](../security-catalog/PiInvocation.lean) |
| 工具体的动作和资源 | 原装写入、编辑及部分本地执行后端有独立定理。四个定时任务工具已接到 Host 服务。创建、修改及删除已接到任务表请求。读取也已接到表接口，分页合法的 list 枚举整个 Host 表，view 按本次 ID 查一项。[读取权限](../security-catalog/ScheduleReads.lean) [定时任务主体与资源](../security-catalog/ScheduleAuthority.lean) · [创建目标](../security-catalog/ScheduleTargets.lean)还需对默认部署中每个受控入口给出统一的主体、策略和最终交付关系。[原装编辑](../security-catalog/ApprovedEdit.lean) | 默认列表为 read、bash、edit、write。读、写和 Bash 已分别把模型与嵌套入口接到文件或进程请求。原装嵌套 write 的建目录和写文件均要求分派时定义可调用，钩子最终拒绝会排除这两种请求。原装 edit 现已从两种入口接到访问检查、读取与写入。三类文件请求都使用入队前解析的同一路径，写入内容接到原有匹配器。[编辑权限](../security-catalog/PiEditAuthority.lean)[会话构建与资源定理](../security-catalog/PiStockSession.lean) 将四者接到同一注册表、会话目录和本次通过检查的参数对象。仍需穷尽真实配置与恢复路径能引入的其他实现。操作系统账户决定最终能访问哪些资源。[读](../security-catalog/PiStockRead.lean) · [写](../security-catalog/PiStockWrite.lean) · [编辑](../security-catalog/PiEditMatch.lean) · [Bash](../security-catalog/PiShellAuthority.lean) |
| 完整性的证据 | 需要从固定部署的入口、注册及调度源码推出所有受控执行均经已证策略，并覆盖跨异步步骤的身份、参数和资源绑定。 | 需要从运行时注册、恢复与分发源码推出所有适用入口均有对应定理，并明确会话授权与工具实际使用的本地资源之间的边界。 |

两侧的源码投影均有差分证据。整条 P1 的验收还要求说明源码中的每种相关执行如何落入这些定理；单个投影的编译成功、模型之间的等式及一组运行对照，分别只能证明各自覆盖的环节。

对 Pi 普通及嵌套调用，恢复后四个原装直接工具的名字可以追到磁盘分支或启动名单。已将恢复后启用的原装 ls 接到目录枚举及各条 stat 请求。[目录资源授权](../security-catalog/PiListAuthority.lean) 会话目录只决定相对路径的解析基准，账户权限由操作系统执行。对 DSH，默认 Web 四份预设的插件声明已逐行抽取，后台任务的取消已接到原装 jobs-local 的所有者检查与生产者回调。Host 自身的注册、动态产生的实现及尚未建模的工具体仍影响整体 P1 的验收。[恢复后的资源请求](../security-catalog/PiRestoredResources.lean) · [预设声明](../security-catalog/WebPresetAuthority.lean) · [后台任务授权](../security-catalog/JobAuthority.lean)

### 文件与附件后端的授权边界

| 入口 | 本次证明到达的资源 | 前提与剩余边界 |
|---|---|---|
| Pi 新会话和恢复会话中的原装 `edit.execute`，含模型及嵌套调用 | 定理把下列四类 Node 文件请求追到本次进入的工具定义、通过校验的参数对象和执行前钩子（若存在）的决定。恢复时还能追到磁盘分支或初始名单。先对入队路径发出 `realpath`，队列回调按原先计算的文件路径调用 `access(R_OK \| W_OK)`、`readFile`、`writeFile(path, text, "utf-8")`。写入参数含读取时的 BOM 和匹配器算出的编辑结果。写入请求发出后仍可能失败。 | Node 适配器从固定源码的导入和函数实参抽取。队列调度、Node 调用结果和读取时解码出的文本由宿主提供。钩子及异步间隔可改变参数对象，定理明确采用执行到相应位置时的字段。文件访问沿用本机账户权限。TUI 的 `renderCall → computeEditsDiff` 是另一处文件读取入口。它的展示权限需单独核对。[文件操作定理](../security-catalog/PiEditNode.lean) |
| DSH 默认 Web 预设中登记的 `read_image` | 对一次已进入原装附件后端的执行，整串操作都来自同一个获准槽位、选中的注册实例和输入字节。临时文件创建、写入、已有对象校验、清理及目录同步也包含在轨迹中。该结论对成功和出错的后端执行都成立。 | 语义输入包括注册历史、Host 的文件与附件服务以及编解码和散列原语。存储定理从已通过附件准备的请求开始，目录同步追到辅助函数入口。[注册与存储定理](../security-catalog/ImageRegistryLink.lean) |

### P1 的搜索、PowerShell 和持久终端路径

- 方法 `createAllToolDefinitions` 返回八个原装定义。Lean 从实际进入分派的定义反推注册历史：命中后来注册的定义，或者命中八个原装定义中的某一个。以无额外注册的注册表恢复会话时，文件能改变启用名单，不能凭空产生第九个定义。实际 Pi CLI 还随附 `llama.cpp`、`codemode`、`tool-search`、`mcp` 四个扩展工厂。已核对其中 `codemode` 和 `tool_search` 两个工具的原始声明均为默认不激活、仅对模型可见；即使恢复的名单含有它们，保留这一可见性时，嵌套调用也无法进入。下文覆盖模型入口的工具搜索。codemode 的 worker 与模型接口、MCP 动态注册仍需单独覆盖。[注册表覆盖定理](../security-catalog/PiRegistryCoverage.lean)
- Pi 的原装 `grep` 和 `find` 在同一权限入口之后分别启动 `rg` 和 `fd`。从有效恢复分支可追到工具对象、通过校验的参数、最终钩子、可执行程序来源、完整参数数组和启动目录。搜索目录时 `rg` 在该目录中搜索 `.`；文件查询直接传文件路径；`fd` 把搜索根目录放在最后一个参数，启动时继承 Pi 进程目录。源码对照记录了缓存检查、PATH 版本探测、目录检查和搜索进程请求，也覆盖检查途中取消。安装器目前只建模到调用与返回路径，安装过程中的网络和磁盘操作尚待连接。系统路径原语、JS 数值转换和宿主 IO 结果仍是输入。[搜索进程授权定理](../security-catalog/PiSearchAuthority.lean)
- Pi 的原装 `powershell` 在恢复后的模型和嵌套入口共用同一个注册与授权定理。Windows 会先发起 `where` 查询并探测候选文件，再检查超时、取消和工作目录。解释器选择成功后，提交给进程接口的程序、参数数组、命令和目录都有对应结论。非 Windows 的这条路径没有查询或启动请求。源码对照覆盖同名原装工具正常进入、工具未激活、最终拒绝、参数错误和取消等情况。模型中的系统查询结果和 Windows 路径原语来自宿主。Shell 输出临时文件的授权见下文。[注册与拒绝定理](../security-catalog/PiBuiltinDispatch.lean) · [解释器与命令行定理](../security-catalog/PiPowerShellAuthority.lean)
- DSH 的 `minimal` 预设在非 Windows 声明持久 Bash，在 Windows 声明持久 PowerShell。发送、读取、发信号和关闭都先按终端 ID 找到记录，再比较 Agent 对象身份。原装工具的首个命令发送从批次槽位、该槽位的授权和 Agent 引用接到本地 PTY 的 `terminal.write`。Lean 核对了目标终端、包装后的文本和提交用的回车。写入前异步检查返回时还须由同一个操作持有发送位置。这里覆盖模型命令输入。终端创建的进程授权见下文。终端清理、Bash 初始化写入、模拟器自动应答仍需各自的交付定理。该组合以工具查找结果、回调正常到达和宿主对象身份映射为观察量。[所有权检查](../security-catalog/TerminalAccess.lean) · [终端输入](../security-catalog/PersistentInput.lean)

- Pi 的模型调用原装 `tool_search` 后，搜索从当前候选里挑名字，真正写入 `agent.state.tools` 时，接收这次调用的会话会再查自己的注册表和启用权限。Lean 证明写入的每个工具都通过这次复查，并追踪扩展运行时实际绑定到哪个会话。源码对照直接记录名单赋值，包括绑定换到另一会话和赋值后重建提示词抛错。排名分数、挂钩及宿主操作的结果仍用模型输入表达。[名单授权](../security-catalog/PiSearchGrant.lean) · [会话绑定与恢复入口](../security-catalog/PiSearchGrantBinding.lean)
- DSH 持久终端创建时按所有者的会话选择沙箱模式。对于已接入事件系统并安装拦截器的会话，只要该 Agent 正在创建终端或仍持有终端，每次追加都保持此前的有效模式。一次批量追加里只要含有被拒的模式变更，整批都不会写入日志。证明要求各次检查时活动持续存在；本地进程启动时采用的参数见下一条。[终端模式定理](../security-catalog/PtyMode.lean)

- DSH 原装持久 Bash 和 PowerShell 在创建新终端时共用同一条路径。对 `minimal` 模型入口，Lean 将本次槽位的授权接到 Agent 对象、该 Agent 所属会话的沙箱策略、工作目录和本地 PTY 请求。受限模式提交给进程服务的 argv 必须来自 sandbox.confine。提取器逐条翻译完整的 spawnArgv 函数体；Lean 解释这段语句，并证明对所有建模输入，其返回值与终端启动定理使用的参数函数一致。同时保留沙箱缺席、调用失败与直接启动的不同轨迹。[函数体语义与资源衔接](../security-catalog/PtyArgRefinement.lean)直接启动时，node-pty 收到其中的程序和剩余参数；经过 Linux scope 时，node-pty 收到 systemd-run，原 argv 完整排在 runner 参数之后，目标工作目录另写入启动请求。验证覆盖上述交付点。[工具槽位到沙箱授权](../security-catalog/PtyLaunch.lean) · [本地 PTY 调用](../security-catalog/PtyAllocation.lean)
- DSH 基础部署装载本地沙箱。没有环境或会话模式覆盖时，基础配置采用 `workspace-write`。对上述持久终端新建路径，若到达 PTY 分配器，Lean 将同一次调用的放行、登记中的 Agent、该会话选定的目录和平台后端的完整启动参数联系起来。工作目录依次取会话工作目录服务、会话头、部署根目录。Linux 后端请求的额外目录可追溯到部署配置或本会话登记，以及本地目录校验结果。Windows 采用自己的 ACL 参数，部分后端的探测结果也允许部分强制执行。文件系统查询、探测结果、系统调用和 Linux 启动器后续执行仍是信任边界。[从工具槽位到本地沙箱和分配请求](../security-catalog/PtyProvider.lean)
- DSH Web 四份原装预设均声明了 `tool-fs`。将每行配置与插件 schema 默认值、注册函数的条件逐项对齐后，`minimal` 的这一个插件仅在附件服务挂载时提供 `read_image`。其余三份预设声明 `read`、`write`、`edit`，附件服务挂载时再加 `read_image`。四份配置都关闭了 `apply_patch`。对名字属于这一集合的顶层槽位，Lean 将放行条件与原装执行器对应；PTC 的顶层只接受 `run_code`。作用域注册历史另行追踪定义实例和注册令牌，保留其他插件的同名定义、卸载和延迟注入。[预设和注册历史](../security-catalog/WebFsSurface.lean)
- 在 `minimal` 的 `read_image` 路径上，一次提交给附件服务的图片有对应的批次槽位、获准的原装工具体和支持图片的模型路由。读取使用该 Agent 的工作目录解析结果和本次调用的取消信号。实际传给 `createReadStream` 的是目标键，传给 `saveImage` 的是这条流返回的字节，大小同时受单图上限和消息上限约束。扩展名或无扩展名文件的签名决定 MIME，附件名取显示路径的文件名。工具查找命中原装定义、本次执行对象中的路径与信号、路径解析、模型信息查询和流返回值都是这里的观测输入。[图片读取与提交](../security-catalog/ImageReadAuthority.lean)
- 同一次 `read_image` 调用现在可以追到本地附件后端的 `link(临时路径, 对象路径)`。临时路径来自附件目录、`tmp` 和本次 UUID。最终路径来自 `DSH_HOME/attachments/v1/objects`、规范化结果的 SHA-256 摘要前两位和完整摘要。存储层只按检测到的媒体类型接收同类型输入，追踪的写入字节来自规范化函数。新对象成功时硬链接成功，复用旧对象时须先收到 EEXIST 再读回目标核对摘要。两条成功轨迹随后都移除临时路径、请求设置目标为 `0400` 并调用目录同步。晚到的错误保留已发出的请求。定理把编解码、Node 的路径与摘要原语、UUID 和宿主 IO 作为边界；目录同步观察到辅助函数入口。失败清理只追到请求的路径名，路径当时指向哪个文件由文件系统决定。[授权槽位与最终路径](../security-catalog/ImageStoreAuthority.lean) · [成功轨迹穷尽证明](../security-catalog/ImageStoreTrace.lean)
- Web 包出厂在 `agent-preset-registry` 选择 `standard`，基础包声明 `attachment-local`。从固定版 YAML 取出这两个值后，Lean 检查了 `standard` 本身的执行器及文件工具注册。对任意建模的批次、平台和附件挂载状态，这个预设下 `read_image` 的请求序列等于上文已经证明的序列。由此，允许、询问、拒绝、附件服务缺席以及发布后出错都适用同一条资源结论。实际运行仍需由原装定义处理该次调用，文件系统原语沿用上文的边界。[默认预设到最终资源](../security-catalog/ImagePresetAuthority.lean)
- DSH 在进入工具体前重新查找实际定义。现在可以从一次 `read_image` 的对象链接往回找到获准槽位、这次查找选中的定义对象、注册记录的序号、所属作用域和原装文件插件的注册位置。模型步骤额外比较采集时与执行时的注册身份，同一对象重新登记也会得到新身份。普通调用采用当前可执行定义。这条链从带来源的注册历史计算原装标记；其他插件的登记单独保留。对照用固定源码在内存中从实际批调度运行到附件后端的硬链接请求，包括继承、同名覆盖、撤销、关闭步骤和最终拒绝。运行时给定的注册事件和作用域链怎样从完整部署启动及执行中产生，仍是全局证明的前提。[注册来源](../security-catalog/ImageRegistration.lean) · [最终资源定理](../security-catalog/ImageRegistryLink.lean)
- Pi 两种入口从保存的分支恢复工具之后，一次成功进入可以定位到注册表中同名的最后一份许可定义，包括扩展覆盖。固定静态注册表的每次进入都落在八个内置工厂和两个随包工具中；定理给出具体定义、参数 schema 和本次经验证的参数。恢复后的嵌套分派还会应用可见性规则，因此在这份静态注册表中只可能进入八个内置工厂。八个直接内置工具在有恢复消息时，其调用名须在选定分支的工具声明重放结果中。恢复后原装写工具的首次 `realpath` 请求也有从文件分支到路径实参的定理。扩展安装和回调效果仍按实际部署另计。[恢复后的定义及文件查询](../security-catalog/PiRestoredDispatch.lean)
- Pi 新建默认会话的原装 `write` 在两种入口均会向 `realpath` 查询文件，这是排队登记时的第一次文件系统访问。Lean 将查询参数追到该会话的原装写工具、通过验证的参数对象、钩子结果和会话目录。登记回调开始且参数路径解析成功时即可发出查询。文件系统回报错误或后续取消时，这次查询仍然发生。授权规则选择工具名；下游访问范围还取决于 Node 路径语义和运行账户。对任意路径策略，另一定理给出充要条件：如果要约束所有获准参数发出的查询，每个这类参数解析出的目标都必须满足该策略。应用这条定理时要给出部署实际采用的参数约束。[查询授权定理](../security-catalog/PiWriteLookup.lean) · [Pi 固定版本的默认账户权限说明](https://github.com/earendil-works/pi/blob/cf9b1ba2afff889d676cfe76a87357bf5478f171/packages/coding-agent/docs/security.md)


- Pi 的 MCP 扩展在会话启动时读取全局配置，项目受信任时还读取项目配置。若相应文件均缺席且服务注册表为空，本次启动不会调度连接。即使扩展随 CLI 一起安装，这次启动也没有 MCP 连接带来的工具。核对使用原装配置读取、注册表和扩展启动回调；可使后续状态改变的动态注册与既有配置另计。四个初始原装工具的资源结论要求会话使用静态原装注册表。[启动条件](../security-catalog/PiMcpStart.lean) · [初始工具与资源](../security-catalog/PiFreshPermissions.lean)
- Pi 的 Bash 和 PowerShell 将溢出输出写到操作系统临时目录。模型与嵌套调用均须进入这一次获准的原装工具。新文件的名称来自工具自带的前缀、8 个随机字节和 `.log` 后缀，创建请求携带 `wx` 与 `0600`。整份输出的回读请求使用同一流记录的路径。流先报告打开、随后报错，才会对该路径请求清理；一次输出最多请求删除一次。Lean 对固定版本流监听器的完整语句投影和任意事件序列做了检查。这里观察 Node 收到的文件名、标志和权限；打开和删除之间的文件身份、文件权限最终如何实施取决于文件系统。输出来自获准工具体在本次调用中创建的累加器；字节计数、解码结果和回调顺序是观测输入。[文件路径和清理次数](../security-catalog/PiShellOutputFile.lean) · [调度、恢复、最终拒绝](../security-catalog/PiShellOutput.lean)


- 对 Pi 八个原装定义和两个静态声明的扩展工具，已从工厂和会话源码取出实际可见性。在当前注册表只有这些名字与对应可见性时，即使恢复的会话启用了 `tool_search`，任意查询都没有可加载的命中，也不会写入启用名单。对新建、无恢复记录、无额外工具和筛选规则的会话，构造器首次刷新注册表后，模型入口与嵌套入口都只能选到原装 read、bash、edit、write。每个实际进入的工具都能接到该工具已有的文件或进程资源模型。恢复状态或动态注册改变名单后，适用各自的恢复与注册定理。[新会话的两个入口与资源定理](../security-catalog/PiFreshPermissions.lean)[静态注册表与搜索](../security-catalog/PiSearchDefaults.lean)

## 证据与边界

[提取器](extract.cjs) 校验源文件 SHA-256，读取 TypeScript AST 中的返回标签、分支条件、调度出口和实际调用点，把一次调用的控制流投影为 LemmaScript 支持的纯函数。LemmaScript 生成 Lean 定义，Lean 检查定理。提取器、调度槽与一次调用的对应、回调与异常的抽象是受信部分；这里尚无完整 TypeScript 语义到该投影的精化证明。

两条定理从权限回调给出决定的位置开始。Pi 的钩子、DSH 的审批服务和守卫的内部决策属于输入。任意插件自己在回调里执行代码、其他调用产生的副作用、操作系统对权限的强制执行都在证明范围以外。

[运行对照](compare.cjs) 从同一批源码取出实际调度函数，用只记录调用位置的工具替换业务工具，在两项混合的批次中逐项对比工具体的进入情况。Pi 覆盖串行、并行、直接调用及取消时机；DSH 覆盖独占、并行、直接拒绝、守卫、审批及回调异常。审批、工具注册和外部环境由夹具提供。

## 复现

使用仓库已有的 LemmaScript 工具链（提交 `a3eee9168434d7dec79447e00fcb70d2682d4c0a`，Lean 4.34.0）。初始化本仓库的 `upstream` 子模块，并把 `lean`、`lake` 加入 PATH。从仓库根目录运行：

```sh
LSC_ROOT=/path/to/built/LemmaScript ./experiments/permission-entry/check.sh
```

默认从 Pi 官方仓库下载固定提交的单个文件。离线复查时把 `PI_AGENT_LOOP` 设为该提交的 `packages/agent/src/agent-loop.ts`。命令在临时目录生成中间代码，执行源码对照，使用 `-DwarningAsError=true` 编译生成的方法、纯函数、二者的等式和权限定理。

对 103 组调度场景里的 203 个实际槽位，脚本分别用纯函数、生成的方法链和投影语法树的解释结果检查是否进入工具体，共 609 条断言。Lean 对任意建模输入证明两条链返回同一进入判定，生成方法的结果为 `some false` 时，拒绝已经正常返回。[生成方法上的 P1 定理](MethodPermissions.lean)


### 权限投影的独立语义检查

脚本用 TypeScript 编译器读取送入 LemmaScript 的 `PermissionProgram.ts`。这十个函数使用布尔值和字符串。脚本把变量引用、严格相等、取反、条件表达式、分支、局部常量、块和返回语句按 AST 结构写入 Lean。解释器按顺序执行语句，在块退出时恢复外层绑定，遇到返回就停止执行后续语句。创建语法树的代码遇到当前范围以外的语句会报错。[AST 转换](permission-ir.cjs) · [解释器](PermissionIR.lean)

每个函数都有一条定理：对任意布尔值和可表示的字符串实参，解释这棵树得到的带类型返回值等于对应生成方法的结果。最终两条 P1 定理把这些解释后的函数组合到同一调度槽位。拒绝和允许路径均与原先的进入判定一致。上游完整方法中的回调、环境读取与异步调度如何映射为投影的输入，仍由固定源码提取和运行对照单独检验。[组合定理](SourcePermissions.lean)
