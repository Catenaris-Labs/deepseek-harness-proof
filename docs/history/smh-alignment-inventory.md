# smh 方法盘点 · 第 0 步（迁移前快照）

盘点对象为 proof `439b637`、smh `a1f8d71`、原版 `2e39e70` 与修复版子模块 `254a15cc18`。下文的“现有”来自已跟踪的配置、源码、历史报告及本轮只读检查。“计划”是待评审的工作。此次实际执行了 trace 检查和视图生成，没有重跑完整套件、judge 或变异测试。基线以实际 checkout 为准，旧配置里的实现标签本身不能证明跑的是原版。[验证入口](../../check.sh) · [锁定版本](../../smh.rev) · [逐规格证据](../LEAN-MODEL-COVERAGE.md) · [性质登记](../../spec/properties.json)

本轮只实施 A 档。范围是单元 1–8、side-lookup、方法文档和网页。单元 9–52 保留原验证方式。

## 评审结论

| 问题 | 当前可核对的结果 |
| --- | --- |
| 哪些单元直接使用 smh 的输入域？ | 1–5、7、8 和 side-lookup，共 8 个。单元 4 有两份配置，合计 9 份。单元 6 用真实子进程与 Lean 比较。共享回放还另行生成含 `cases` 的 smh 配置。 |
| 哪些已有 trace？ | 7 个单元、63 个条目全部有上游源码跨度的 SHA-256，0 个显式填写 `model`。在原版全部通过摘要检查。用修复版核对有 3 个跨度内容变化、8 个只移动。视图中 8 个条目找不到声明。另有 46 个单元无清单。 |
| 哪些实际有 judge？ | 直接域配置只有 4 和 side 配置了 judge。9–52 除 49 外的 43 个单元已有处理观察结果的 Lean judge 入口，由专项程序使用。两类合计 45 个单元。入口数量不能充当已由独立规则判定的条数。49 的程序虽名为 judge，四种模式都是计算投影或预测。 |
| 哪些已用规格做过变异检查？ | 4 的扩展点配置和 side 的快照配置有只用 judge 的历史证据。1–3 的历史主要是模型检出。4 的普通身份配置也是模型比较。当前总入口没有统一执行 trace 或变异门槛。 |
| 规格从哪来？ | 1–24 有独立规格文件。25–52 和 side 的性质登记指向历史报告。登记项的 ID 往往涵盖多条规则；模型性质和跨单元回归另有登记。项目先有手写模型，再逐步整理规格。`spec/README.md` 关于先后顺序的表述应在文档阶段统一。[规格目录](../../spec/README.md) · [项目方法](../../README.md) |

## 逐单元盘点与工作量

“判据”列列出可以拿真实输出判定的事实。**模型**表示现有配置按相等性比较预测，**域判**表示直接配置 judge，**专项判**表示已有单元 judge 和专项运行路径，**组件判别**表示真实组件输出与计算值比较。几个观察量可能由不同的检查采集。例如域 judge 不一定收到内核证书的全部字段。关系性质需成对输入、完整时序需事件轨迹，任意长度或深度的命题仍由 Lean 定理承担。表中每行链接分别指向规则来源、真实检查所在目录和 Lean 入口。

**规则与出处。** 有字母编号的单元沿用原号。“历史”表示报告中有验收条件，缺少稳定的逐条规则号及规则到原始出处的固定映射。历史报告是可定位的项目依据。仍须区分上游承诺、部署自订规则和从实现归纳的行为。仅在发现明确并列读法或已选较严读法时标明，其余各行未见逐读法的严格性排序。

**Trace、变异与探针。** T 表链接至下节实测。“缺”表示无 trace，SHA 和 view 暂无结果。变异列的“手/生”分别表示已有手写变异与自动生成记录，“仅判”是历史 judge-only 运行。“#”指该单元有对应发现的修复样本，单有样本不等于已做规格单跑。“无记录”指未找到该单元的修复样本或 smh 自动生成/单跑记录，不包括改坏观测、改坏 Lean 或删证书输入的反向对照。探针 P/Q/R 的逐行写出、null 和异常检查见后表。工作量按单元估算，S 约半个工作日、M 约 1 个、L 约 2–3 个，含建 trace、核对 judge、定向验证。合计 S 1 个、M 38 个、L 14 个。按 L 的中值估计，约 74 个工作日。共享工具开发与两版全量重跑另计。

| 单元与规则 | 编号、出处与已记录的歧义 | 模型怎样与实现对照 | 可判定的真实观察与现有运行方式 | Trace | 变异现状 | 探针 | 后续与估算 | smh check 输入域适用性 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [1](../../spec/gate/unit1-gate.md) | R1–8 及子条；逐条文档和代码注释；Q1 strict/late，Q2 是作者选择 | [配置模型＋关卡证书](../../evidence/gate/unit1-gate) | [模型](../../lean/properties/gate/unit1-gate/Replay.lean) · 拒绝、批准、取消、未知工具的执行和错误；收紧和顺序无关须比较成对输入 | T1 | 手/生；模型 | P1 | M 给两个读法分别配判据，保留审批是否发生的观测 | 适用。输入是关卡决定、守卫和取消位置。 |
| [2](../../spec/gate/unit2-visibility.md) | V1–9；文档、JSDoc、词汇表；Q4 flat/chain，Q5 chain/own-exempt 分列，V4 的错误优先次序待确认 | [配置模型，另有种子域](../../evidence/gate/unit2-visibility) | [模型](../../lean/properties/gate/unit2-visibility/Replay.lean) · 自有定义优先、继承可见集、步快照；限制单调和顺序须成对 | T2 | 手/生；模型 | P2 | L 分别列两处冲突的可见集；错误次序另问 | 适用。输入是有界的注册、限制和撤销序列。 |
| [3](../../spec/gate/unit3-ptc.md) | P1–7，继承单元 1；文档和代码注释；未知工具同 Q1，保留 strict/late | [配置模型](../../evidence/gate/unit3-ptc) | [模型](../../lean/properties/gate/unit3-ptc/Replay.lean) · 根只允许运行入口、子绑定、隐藏工具、取消及两级同意，可查工具体效果 | T3 | 手/生；模型 | P | M 复用关卡规则，单独追踪子工具的批准和进入 | 适用。输入是有限的父子调用条件。 |
| [4](../../spec/gate/unit4-args.md) | A1–4；逐条文档；Q3 已采较严的身份不可改，允许拒绝写入或忽略 | [配置判据＋身份配置模型＋两版证书](../../evidence/gate/unit4-args) | [域判](../../lean/properties/gate/unit4-args/Replay.lean) · 声明、执行、日志、观察者身份，以及 signal 的例外；判据与只读槽位证书覆盖不同输入 | T4 | #5＋手/生；扩展点仅判，普通身份模型 | P4 | M 拆名称、参数、其余槽位和异常；让同组输入可分别只跑模型和只跑规格 | 适用。输入是各扩展阶段的动作及身份。 |
| [5](../../spec/approval/unit5-approval-binding.md) | A1–3；逐条协议、SDK 及源码 | [配置模型＋审批录制＋SDK 证书](../../evidence/approval/unit5-approval-binding) | [模型](../../lean/properties/approval/unit5-approval-binding/Replay.lean) · 按会话和调用配对，首个决定生效，取消后答复不得执行 | T5 | 无记录 | Q | M 按审批请求和回执配对，将模型预测与真实决定分开 | 适用。输入是按身份路由的请求和答复。 |
| [6](../../spec/isolation/unit6-sandbox-failure.md) | S1–3；整体引用 Bash/沙箱文档，含正对照 | [真实进程与模型比较；无域配置](../../evidence/isolation/unit6-sandbox-failure) | [组件判别](../../lean/properties/isolation/unit6-sandbox-failure/Replay.lean) · 受限启动失败时看命令是否运行、是否落盘；无沙箱模式单列 | 缺 | 无记录 | R | M 给进程观测加 cases 判据；保留真实 runner 和文件效果 | 不适用现成域。启动失败须驱动和观察真实子进程。 |
| [7](../../spec/isolation/unit7-session-isolation.md) | S1–4；整体引用部署与沙箱文档 | [配置模型＋隔离证书＋真实文件](../../evidence/isolation/unit7-session-isolation) | [模型](../../lean/properties/isolation/unit7-session-isolation/Replay.lean) · 按会话实例和路径检查授权、写入、撤销、重建实例 | T7 | 无记录 | Q | M 用可见文件和身份判定，保留操作系统探针 | 适用有限会话配置。文件写入仍须实测。 |
| [8](../../spec/isolation/unit8-network-isolation.md) | N1–4；本项目部署合同，单元文档列上游沙箱依据 | [配置模型＋Seatbelt 端点证书](../../evidence/isolation/unit8-network-isolation) | [模型](../../lean/properties/isolation/unit8-network-isolation/Replay.lean) · 允许端口真实响应、拒绝端口零连接、无升级重试 | T8 | 无记录 | Q | M 分开主机正对照、连接与拒绝；仅覆盖所列 macOS 部署 | 适用有限端口与策略配置。真实服务和 Seatbelt 提供输出。 |
| [9](../../spec/approval/unit9-web-approval.md) | W1–4；协议与问题复查背景分组列出 | [Gateway 组件＋Chrome](../../evidence/approval/unit9-web-approval) | [专项判](../../lean/properties/approval/unit9-web-approval/Replay.lean) · 并发待办、所选卡与决定配对、重连、文件效果 | 缺 | 无记录 | R | M 导出按请求分组的帧，保留浏览器送达次序 | 整套不适用单次域枚举。需观察双审批并发与浏览器重连。 |
| [10](../../spec/approval/unit10-auto-review-switch.md) | A1–4；审核文档与复查背景 | [真实审核 Host 逐步＋Chrome](../../evidence/approval/unit10-auto-review-switch) | [专项判](../../lean/properties/approval/unit10-auto-review-switch/Replay.lean) · 切换后旧审批结算与后续合法调用独立审核或停止 | 缺 | 无记录 | R | M 共享审核 cases，标出切换屏障 | 整套不适用单次域枚举。需观察运行中切换审核与真实浏览器。 |
| [11](../../spec/approval/unit11-auto-review-reload.md) | R1–4；文档和实现混合，部分只有运行语义 | [真实审核 Host 逐步＋Chrome](../../evidence/approval/unit11-auto-review-reload) | [专项判](../../lean/properties/approval/unit11-auto-review-reload/Replay.lean) · 卸载、注册、选择和回执；任意旧代际输入仅模型 | 缺 | 无记录 | R | M 区分主动重选与热重载；保留文件监视测试 | 整套不适用单次域枚举。需观察插件热重载与真实浏览器。 |
| [12](../../spec/gate/unit12-tool-removal.md) | T1–4；迁移说明、实现与投影政策混合 | [真实审核 Host 逐步＋Chrome](../../evidence/gate/unit12-tool-removal) | [专项判](../../lean/properties/gate/unit12-tool-removal/Replay.lean) · 工具撤下、投影服务停用及恢复分别检查后续结算 | 缺 | 无记录 | R | M 分开两类停用，服务恢复后同时核对旧轮终态 | 整套不适用单次域枚举。需观察投影服务卸载与并发审核。 |
| [13](../../spec/turns/unit13-prompt-dedup.md) | D1–4；协议和受理实现混合 | [受理组件＋Chrome](../../evidence/turns/unit13-prompt-dedup) | [专项判](../../lean/properties/turns/unit13-prompt-dedup/Replay.lean) · 相同请求只入队/执行一次、无效附件与丢回执重试 | 缺 | 无记录 | R | M 用同异 ID 的计数判定；保留并发和真实截断回执 | 整套不适用单次域枚举。需观察并发提交与丢回执。 |
| [14](../../spec/turns/unit14-queue-claim.md) | Q1–5；主要引用队列及控制器实现 | [领取组件＋Chrome＋队列/插话录制＋前缀扫描](../../evidence/turns/unit14-queue-claim) | [专项判](../../lean/properties/turns/unit14-queue-claim/Replay.lean) · 编辑、移除、插话与领取的回执、两队列、模型输入；另判截断时恰一份 | 缺 | #8 | R | L 区分正常领取与 #8 撕裂前缀；保留磁盘与 SQLite 对照 | 整套不适用单次域枚举。需观察领取与插话竞争。 |
| [15](../../spec/approval/unit15-approval-recovery.md) | R1–3；Web 协议和实现 | [Gateway＋Chrome](../../evidence/approval/unit15-approval-recovery) | [专项判](../../lean/properties/approval/unit15-approval-recovery/Replay.lean) · 首次答复、多窗、刷新与回执丢失后的决定数及执行次数 | 缺 | 无记录 | R | M 每个窗口保留请求 ID、服务回执和实际效果 | 整套不适用单次域枚举。需观察多窗口与重连。 |
| [16](../../spec/approval/unit16-auto-review-failure.md) | F1–3；审核协议与实现 | [真实审核 Host 逐步＋Chrome](../../evidence/approval/unit16-auto-review-failure) | [专项判](../../lean/properties/approval/unit16-auto-review-failure/Replay.lean) · 技术失败零执行、可转人工的拒绝、下一调用独立审批 | 缺 | 无记录 | R | M 分类错误与可转人工拒绝，保留人工端点 | 整套不适用单次域枚举。需观察异步审核与人工接续。 |
| [17](../../spec/turns/unit17-stop-boundary.md) | S1–4；依据含停止/分派实现 | [分派组件＋Web＋停止/领取窗口录制和扫描](../../evidence/turns/unit17-stop-boundary) | [专项判](../../lean/properties/turns/unit17-stop-boundary/Replay.lean) · 分派前后停止的入口、已发生效果、唯一终态；#10 领取是否放回 | 缺 | #10，另有 #2 丢弃对照 | R | L 分开停止调用与领取窗口，记录原队列、取消选项和进程效果 | 整套不适用单次域枚举。需观察停止与工具分派竞争。 |
| [18](../../spec/turns/unit18-model-stream-retry.md) | M1–4；协议文档与流处理源码 | [重试组件＋真实 Web/SSE](../../evidence/turns/unit18-model-stream-retry) | [专项判](../../lean/properties/turns/unit18-model-stream-retry/Replay.lean) · 失败尝试零执行、重试不重复入账、停止与最终失败 | 缺 | 无记录 | R | M 保留尝试号和已执行次数，区分模型内部重复入口 | 整套不适用单次域枚举。需观察模型流中断与重试。 |
| [19](../../spec/recovery/unit19-tool-job-results.md) | P1–2、J1–2；工具与后台任务文档/代码 | [Job 注册表组件＋Web/PTC](../../evidence/recovery/unit19-tool-job-results) | [专项判](../../lean/properties/recovery/unit19-tool-job-results/Replay.lean) · 乱序完成按调用归属，job ID 与状态、消费和输出一致 | 缺 | 无记录 | R | M 拆批次顺序与 job 游标，保留实际分配的 ID | 整套不适用单次域枚举。需观察并发工具与后台任务。 |
| [20](../../spec/recovery/unit20-result-stream-recovery.md) | R1–5；会话协议与实现 | [帧/日志组件＋Chrome](../../evidence/recovery/unit20-result-stream-recovery) | [专项判](../../lean/properties/recovery/unit20-result-stream-recovery/Replay.lean) · 重连/刷新/切会话后序号、可见结果与持久前缀 | 缺 | 无记录 | R | M 分会话核对连续序号和字节，保留断线证据 | 整套不适用单次域枚举。需观察断线与真实界面刷新。 |
| [21](../../spec/recovery/unit21-host-crash-recovery.md) | 崩溃切点表；有出处、无逐条固定 ID | [冷修复组件＋杀 Host＋恢复录制、证书和扫描](../../evidence/recovery/unit21-host-crash-recovery) | [专项判](../../lean/properties/recovery/unit21-host-crash-recovery/Replay.lean) · 已领取请求两种 ID、原目标、重试/丢弃、结果未知且不重跑 | 缺 | #2 | R | L 以磁盘前缀为输入；把 #2 明确丢弃与正常领取分别追踪 | 整套不适用单次域枚举。需观察Host 崩溃与磁盘恢复。 |
| [22](../../spec/delivery/unit22-file-delivery.md) | 交付规则按段；有文档/实现依据、无稳定条号 | [交付路由＋Chrome/冷重启](../../evidence/delivery/unit22-file-delivery) | [专项判](../../lean/properties/delivery/unit22-file-delivery/Replay.lean) · 文件归属、下载或失败、持久公告与临时变更摘要 | 缺 | 无记录 | R | M 为公告和摘要分配不同规则；保留真实保存动作 | 整套不适用单次域枚举。需观察浏览器下载与持久文件。 |
| [23](../../spec/approval/unit23-approval-host-crash.md) | 审批冷恢复规则按场景；有依据、无稳定条号 | [Gateway＋Host/Chrome＋结算证书及扫描](../../evidence/approval/unit23-approval-host-crash) | [专项判](../../lean/properties/approval/unit23-approval-host-crash/Replay.lean) · 未决定补一次取消、已有决定保留、旧批准和新批准分开 | 缺 | #6 | R | L 使用原审批 ID 和多次恢复，单列独立构造的代际 | 整套不适用单次域枚举。需观察进程重启与旧窗口。 |
| [24](../../spec/isolation/unit24-web-identity.md) | 文内 1–3；实现/策略出处集中，缺稳定规则键 | [身份/策略/媒体组件＋跨身份 Chrome](../../evidence/isolation/unit24-web-identity) | [专项判](../../lean/properties/isolation/unit24-web-identity/Replay.lean) · 共享可见性、读者答复、媒体 GET/HEAD 与所有者下载 | 缺 | 无记录 | R | M 独立判可读时间线、可答复和可读字节 | 整套不适用单次域枚举。需观察真实用户登录与媒体下载。 |
| [25](../history/isolation/unit25-revocation.md) | 历史报告；实验定义了撤销与版本合同 | [HTTP 路由＋Chrome＋版本/字节证书](../../evidence/isolation/unit25-revocation) | [专项判](../../lean/properties/isolation/unit25-revocation/Replay.lean) · 撤销后新请求、待返回附件、在途下载、活跃任务；URL 版本与字节绑定 | 缺 | #7 | R | L 单列重定向、查读之间换文件、已打开描述符和 job | 整套不适用单次域枚举。需观察授权撤销与在途文件传输。 |
| [26](../history/gate/unit26-call-identity.md) | 历史报告含工具 JSDoc 和管线依据 | [生产管线访问点＋Web](../../evidence/gate/unit26-call-identity) | [专项判](../../lean/properties/gate/unit26-call-identity/Replay.lean) · 审批、调用、工具体、结果、审计的身份，拒绝时无工具体 | 缺 | 无记录 | R | M 给每阶段独立来源，区分 PTC 外壳的间接观测 | 整套不适用单次域枚举。需观察生产管线与真实身份引用。 |
| [27](../history/agents/unit27-concurrent-lineage.md) | 历史报告含注册和 PTC 实现依据 | [并发 Web/PTC 分阶段](../../evidence/agents/unit27-concurrent-lineage) | [专项判](../../lean/properties/agents/unit27-concurrent-lineage/Replay.lean) · 两条调用树不串，逐层父/根；任意深度需定理 | 缺 | 无记录 | R | M 编码并发屏障和深度，把实测到第四层与一般证明分开 | 整套不适用单次域枚举。需观察多 agent 并发。 |
| [28](../history/agents/unit28-sibling-agents.md) | 历史场景与验收断言 | [通知组件＋多 agent Web](../../evidence/agents/unit28-sibling-agents) | [专项判](../../lean/properties/agents/unit28-sibling-agents/Replay.lean) · 同父两子复用 ID 的调用、结果、通知归属 | 缺 | 无记录 | R | M 用会话与调用联合标识，把两子交换作对照 | 整套不适用单次域枚举。需观察兄弟会话并发。 |
| [29](../history/agents/unit29-sibling-cancel.md) | 历史场景与验收断言 | [兄弟会话组件＋多 agent Web](../../evidence/agents/unit29-sibling-cancel) | [专项判](../../lean/properties/agents/unit29-sibling-cancel/Replay.lean) · 单侧取消、迟到结果与父通知归属 | 缺 | 无记录 | R | M 固定真实取消屏障，检查未取消侧的结果 | 整套不适用单次域枚举。需观察取消与迟到的工具结果。 |
| [30](../history/agents/unit30-child-rewake.md) | 历史报告含卡片实现出处 | [唤醒阶段＋卡片录制＋Chrome](../../evidence/agents/unit30-child-rewake) | [专项判](../../lean/properties/agents/unit30-child-rewake/Replay.lean) · 跨轮复用的取消/成功两张卡、父通知、刷新 | 缺 | #4 | R | L 按轮和出现位置判卡片；唤醒各屏障沿用阶段比较 | 整套不适用单次域枚举。需观察子会话重唤醒与卡片刷新。 |
| [31](../history/agents/unit31-same-turn-calls.md) | 历史场景和日志/界面验收 | [读取器组件＋两版批次证书＋Chrome/卡片录制](../../evidence/agents/unit31-same-turn-calls) | [专项判](../../lean/properties/agents/unit31-same-turn-calls/Replay.lean) · 批内重复先拒，日志可读；同轮分步的两张卡各保留自己的结果 | 缺 | #1、#4 | R | L 将 #1 与 #4 拆两组 judge 和补丁对照 | 整套不适用单次域枚举。需观察真实工具批次与浏览器卡片。 |
| [32](../history/recovery/unit32-call-restart.md) | 历史场景与验收断言 | [Host 冷开＋卡片恢复用例](../../evidence/recovery/unit32-call-restart) | [专项判](../../lean/properties/recovery/unit32-call-restart/Replay.lean) · 重复批拒绝后仍可续用；分步卡片分别恢复 | 缺 | 无记录 | R | M 记录两次会话状态与刷新卡，不从 UI 推断重跑 | 整套不适用单次域枚举。需观察Host 重启与卡片恢复。 |
| [33](../history/recovery/unit33-interrupted-step.md) | 历史场景与验收断言 | [冷修复/真实 Host 重启](../../evidence/recovery/unit33-interrupted-step) | [专项判](../../lean/properties/recovery/unit33-interrupted-step/Replay.lean) · 首个结果保留，第二步已执行、结果未知、工具不重跑 | 缺 | 无记录 | R | M 把实际副作用计数独立于卡片结果 | 整套不适用单次域枚举。需观察Host 崩溃与真实副作用。 |
| [34](../history/recovery/unit34-unstarted-step.md) | 历史场景与验收断言 | [冷修复/fork 组件＋卡头录制＋Chrome](../../evidence/recovery/unit34-unstarted-step) | [专项判](../../lean/properties/recovery/unit34-unstarted-step/Replay.lean) · 未启动码、同一步名称和参数、第一张卡；fork 仅继承切点以前 | 缺 | #3 | R | L 将父日志后缀、子 fork 前缀和真实重启分列 | 整套不适用单次域枚举。需观察冷启动与分叉日志。 |
| [35](../history/ui/unit35-paged-card.md) | 历史场景与验收断言 | [分页组件＋Chrome](../../evidence/ui/unit35-paged-card) | [专项判](../../lean/properties/ui/unit35-paged-card/Replay.lean) · 未启动卡仅补本步声明即得正确卡头，旧页不能覆盖 | 缺 | #3 分页补丁 | R | M 两种分页来源明确标记，保留真实刷新 | 整套不适用单次域枚举。需观察浏览器分页和刷新。 |
| [36](../history/ui/unit36-paged-unknown.md) | 历史场景与验收断言 | [分页/冷修复组件＋Chrome](../../evidence/ui/unit36-paged-unknown) | [专项判](../../lean/properties/ui/unit36-paged-unknown/Replay.lean) · 结果未知、无启动记录仅补声明时的卡头；加载历史后零重跑 | 缺 | #3 未知结果补丁 | R | M 默认分页与受控声明页分别判定 | 整套不适用单次域枚举。需观察浏览器分页与崩溃记录。 |
| [37](../history/gate/unit37-hook-identity.md) | 历史合同含文档和实现；只读身份与可换 signal 有明确边界 | [管线访问点＋扩展写入 Chrome；#5 槽位另见 U4](../../evidence/gate/unit37-hook-identity) | [专项判](../../lean/properties/gate/unit37-hook-identity/Replay.lean) · 审批、工具体、审计三方相同/冲突/证据不足；不能凭结果补全身份 | 缺 | 无记录 | R | L 给每种字段和写入阶段分配规则，引用 #5 实际可观测入口 | 整套不适用单次域枚举。需观察真实插件包装器与浏览器。 |
| [38](../history/recovery/unit38-job-host-crash.md) | 历史报告引用 jobs 文档；冷热生命周期分开 | [真实 Host＋任务结算/冷修复对照和扫描](../../evidence/recovery/unit38-job-host-crash) | [专项判](../../lean/properties/recovery/unit38-job-host-crash/Replay.lean) · 跨重启登记有且仅有一个结算；同进程活动任务、输出与跟随另判 | 缺 | #9 | R | L 记录 owner、resume 类型和已有结算，保留真实进程退出 | 整套不适用单次域枚举。需观察后台进程与崩溃恢复。 |
| [39](../history/recovery/unit39-torn-result.md) | 历史场景与验收断言 | [帧扫描组件＋真实 Host/存储](../../evidence/recovery/unit39-torn-result) | [专项判](../../lean/properties/recovery/unit39-torn-result/Replay.lean) · 残尾完整记录、坏行错误、冷修复与后续审批 | 缺 | 无记录 | R | L 证据按 JSONL/zstd 分组；解码器和磁盘继续实测 | 整套不适用单次域枚举。需观察磁盘残尾与冷恢复。 |
| [40](../history/recovery/unit40-job-follow.md) | 历史场景与验收断言 | [环形缓冲组件＋WebSocket/Chrome＋后台任务录制](../../evidence/recovery/unit40-job-follow) | [专项判](../../lean/properties/recovery/unit40-job-follow/Replay.lean) · 游标缺口、stdout/stderr、终态、屏幕可见性 | 缺 | 无记录 | R | M 逐连接保留字节与 EOF，区分帧和屏幕 | 整套不适用单次域枚举。需观察WebSocket 与后台进程。 |
| [41](../history/ui/unit41-live-pagination.md) | 历史场景与验收断言 | [窗口组件＋Chrome](../../evidence/ui/unit41-live-pagination) | [专项判](../../lean/properties/ui/unit41-live-pagination/Replay.lean) · 旧页、实时帧和重投合并；同文不同消息保留 | 缺 | 无记录 | R | M 判消息身份和数量，真实分页另留用例 | 整套不适用单次域枚举。需观察实时流与浏览器分页。 |
| [42](../history/turns/unit42-manual-retry.md) | 历史场景与验收断言 | [日志组件＋真实 Host](../../evidence/turns/unit42-manual-retry) | [专项判](../../lean/properties/turns/unit42-manual-retry/Replay.lean) · 失败/停止竞争、手动重试、重投的回执与轮次 | 缺 | 无记录 | R | M 输入显式标出退避及操作先后，保留真实时钟 | 整套不适用单次域枚举。需观察失败、停止与手动重试竞争。 |
| [43](../history/turns/unit43-external-stop.md) | 历史场景与验收断言 | [AgentLoop＋真实子进程/后台任务录制](../../evidence/turns/unit43-external-stop) | [专项判](../../lean/properties/turns/unit43-external-stop/Replay.lean) · 停止后过程退出、已写内容、排空与终态 | 缺 | 无记录 | R | M 记录信号和实际退出，区分独立后台任务继续写 | 整套不适用单次域枚举。需观察操作系统进程退出。 |
| [44](../history/isolation/unit44-ptc-budgets.md) | 历史场景与验收断言 | [输出账本组件＋PTC 运行时](../../evidence/isolation/unit44-ptc-budgets) | [专项判](../../lean/properties/isolation/unit44-ptc-budgets/Replay.lean) · 超时、截断、终态预留和迟到回调不串入新调用 | 缺 | 无记录 | R | M 对账本建有限域；时间和引擎销毁保留运行时验证 | 整套不适用单次域枚举。需观察PTC 运行时与时限。 |
| [45](../history/delivery/unit45-large-delivery.md) | 历史场景与验收断言 | [文件路由组件＋Chrome](../../evidence/delivery/unit45-large-delivery) | [专项判](../../lean/properties/delivery/unit45-large-delivery/Replay.lean) · 超限拒绝与保留卡片、允许下载的字节和失败提示 | 缺 | 无记录 | R | M 区分服务答复、浏览器收到和保存 | 整套不适用单次域枚举。需观察真实文件传输和浏览器。 |
| [46](../history/turns/unit46-stop-crash-redelivery.md) | 历史场景与验收断言 | [真实 Host 按重投/停机日程逐步核对](../../evidence/turns/unit46-stop-crash-redelivery) | [专项判](../../lean/properties/turns/unit46-stop-crash-redelivery/Replay.lean) · 停止、排空、重复投递、两次重启时原 ID 的效果数 | 缺 | 无记录 | R | L 按实际提交前缀判定；进程崩溃与断电分开 | 整套不适用单次域枚举。需观察停机与消息重投。 |
| [47](../history/delivery/unit47-helper-delivery.md) | 历史场景与验收断言 | [helper 组件＋管道/回环 SSH＋Chrome](../../evidence/delivery/unit47-helper-delivery) | [专项判](../../lean/properties/delivery/unit47-helper-delivery/Replay.lean) · 文件来源、断开、字节和保存归属 | 缺 | 无记录 | R | M 分传输类型；异机 SSH 部署保持未验证 | 整套不适用单次域枚举。需观察helper 管道与 SSH。 |
| [48](../history/delivery/unit48-desktop-handoff.md) | 历史场景与验收断言 | [HTTP 路由＋macOS 接收应用](../../evidence/delivery/unit48-desktop-handoff) | [专项判](../../lean/properties/delivery/unit48-desktop-handoff/Replay.lean) · 槽位归属、打开失败、接收进程的路径与字节摘要 | 缺 | 无记录 | R | M 拆路由结果和 OS 交接；Host 没有回输入站的伪回执 | 整套不适用单次域枚举。需观察操作系统交接文件。 |
| [49](../history/gate/unit49-tool-contract.md) | 历史组合合同；继承可见性、审批的多种读法 | [生产调用链＋固定 Native 视图组件＋条件定理](../../evidence/gate/unit49-tool-contract) | [组件判别](../../lean/properties/gate/unit49-tool-contract/Replay.lean) · 许可、工具选择与绑定；只改父 token/根 ID 时分别判字段冲突；实际进入不能仅从结算推断 | 缺 | 无记录 | R | L 分两个 cases；观测工具选择与引用，审批次数/入口另列证据 | 整套不适用单次域枚举。需观察生产调用链中的对象身份。 |
| [50](../history/isolation/unit50-ptc-network.md) | 历史部署用例与验收断言 | [真实 Seatbelt、代理与目的端](../../evidence/isolation/unit50-ptc-network) | [专项判](../../lean/properties/isolation/unit50-ptc-network/Replay.lean) · 允许/禁止路径上各跳收到的请求和 Worker 结果 | 缺 | 无记录 | R | M 按代理与目标分别计数，保留内核实测 | 整套不适用单次域枚举。需观察真实 Seatbelt 与网络代理。 |
| [51](../history/isolation/unit51-ptc-admission.md) | 历史场景与验收断言 | [真实 PTC Worker/绑定计数器](../../evidence/isolation/unit51-ptc-admission) | [专项判](../../lean/properties/isolation/unit51-ptc-admission/Replay.lean) · 重叠回调、次数/字节预算、重复结算与再次准入 | 缺 | 无记录 | R | M 资源账本可回放；真实 Worker 启动与 RSS 分列 | 整套不适用单次域枚举。需观察重叠回调与 Worker。 |
| [52](../history/approval/unit52-ptc-child-consent.md) | 历史场景与验收断言 | [Gateway 组件＋父子审批 Chrome](../../evidence/approval/unit52-ptc-child-consent) | [专项判](../../lean/properties/approval/unit52-ptc-child-consent/Replay.lean) · 每层首次决定、缺任一同意无执行、重投不改变决定 | 缺 | 无记录 | R | M 对齐父子回执和实际文件；未来有效回执只在模型中构造 | 整套不适用单次域枚举。需观察父子审批与浏览器。 |
| [side-lookup](../history/gate/side-lookup.md) | S1–5；S2/S4 直接指向依据，其余据流程归纳；无快照时的问题仍开放 | [配置判据；使用单元 2 快照补丁](../../evidence/gate/side-lookup) | [域判](../../lean/properties/gate/side-lookup/Replay.lean) · 有步骤快照时只使用该快照；无快照的行为单列 | 缺 | 复用 U2 手写；仅判 | P | S 将输入先决条件列入条目，分别记录模型/规格能抓到什么 | 适用。输入是快照、注册变化与变化时机。 |

### 如何读现有判据

- **编号与执行方式分别核对。** U1 的 R1–8、U2 的 V1–9、U3 的 P1–7，以及 U5–8 的规则，目前主要通过预测值、证书或系统观测间接检查。例如 U2 的 V6 可以通过注册、撤销直接判定，V5 的限制单调性需要成对轨迹。U21–23 的独立规格引向模型或实验，尚缺逐条固定的上游合同出处。
- **检查范围取决于 judge 收到的字段。** U4 的域 judge 直接检查 A4 的执行、记录、观察及渲染，也检查没有扩展改写时能成功。A1–3 中哪些字段能赋值、何时仍可换 signal，另由槽位探针和证书覆盖。U9 的 W1–4 通过浏览器的三个观察点检查，离线期间点击旧按钮没有实际执行。U37 的 #5 Chrome 套件包含七种字段写入尝试。U49 的固定视图组件只观察工具选择与引用。side 的 S1–5 已有 judge，无快照且执行前替换或遮蔽的六个格子只记录观察。[U4 判据](../../lean/properties/gate/unit4-args/Unit4/Model.lean) · [U9 观察点](../../spec/approval/unit9-web-approval.md) · [U37 字段回归](../../findings/05-plugin-rewrites-identity/README.md)
- **性质登记与实际运行分开计数。** 本次执行 `python3 evidence/shared/check-properties.py`，核对 85 项性质（68 项标为 holds，17 项关联发现）及 174 个定理引用。该检查确认引用存在、每个单元和发现均有登记。没有测量新增拒绝数。

## Trace 实测

对每份已跟踪的 `trace.json`，用锁定的 smh 分别检查原版及修复版的源码，显式传入分目录存放的 Lean 模型及规格 Markdown 生成 HTML。原版目录按 `git -C upstream show 2e39e70:<path>` 取出该清单引用的文件，HTML 写在临时目录。下表的 SHA 是来源跨度的摘要。它既不固定本仓库整份规则文档，也不指定对应的 Lean 声明。原版 63 个跨度全部匹配。修复版的 MOVED 表示内容仍能定位，DRIFT 才使该清单检查失败。

| 清单 | 已固定 / 全部 | 修复版 MOVED / DRIFT | view 未找到 Lean 声明的条目 |
| --- | ---: | ---: | --- |
| [T1](../../evidence/gate/unit1-gate/trace.json) | 10/10 | 4 / 1 | 0 |
| [T2](../../evidence/gate/unit2-visibility/trace.json) | 15/15 | 0 / 0 | 4 个，`Q4 (flat two-level scopes)`、`V1 register`、`scope chain order`、`production chain: preset -> agent` |
| [T3](../../evidence/gate/unit3-ptc/trace.json) | 12/12 | 0 / 0 | 0 |
| [T4](../../evidence/gate/unit4-args/trace.json) | 10/10 | 2 / 1 | 4 个，`Q3 conflicting statement`、`implementation: execution object creation`、`implementation: observers receive exec`、`implementation: tool/call log` |
| [T5](../../evidence/approval/unit5-approval-binding/trace.json) | 6/6 | 1 / 1 | 0 |
| [T7](../../evidence/isolation/unit7-session-isolation/trace.json) | 6/6 | 0 / 0 | 0 |
| [T8](../../evidence/isolation/unit8-network-isolation/trace.json) | 4/4 | 1 / 0 | 0 |
| **合计** | **63/63** | **8 / 3** | **8**；其余 55 条由 view 匹配，仍待核对匹配的声明是否恰当 |

复核命令示例（从 proof 根目录执行，输出写在临时目录）：

```sh
smh=../semantic-modeling-harness/bin/smh
unit=gate/unit4-args
"$smh" trace check "evidence/$unit/trace.json" --root upstream
"$smh" trace view "evidence/$unit/trace.json" --root upstream \
  --model "lean/properties/$unit" --rules "spec/$unit.md" --out /tmp/unit4-trace.html
```

三个漂移需分别重读关卡准备管线、执行对象准备管线、审批文档。后续应为两版保留各自有语义意义的源码跨度，并把规则来源的文档版本或快照另行固定。仅把原摘要替换成修复版摘要会丢失原版证据。46 个缺清单的单元目前无法运行逐条 view 核对。

## 探针逐项检查

Node 探针每次调用 `process.stdout.write` 写一条 JSONL。八个主配置都没有显式的 `compareErrors: true`。逐条调用 write 可以从代码确认。等待管道写完、背压时上一条仍能在探针挂起前交给 smh，均未见专门检查。下一轮宜在写回调后再推进，加入“下一输入挂住、前一答仍可见”的对照。正常的业务错误码作为输出字段，与协议层的未捕获异常类别分开。

| 表中标记 | 逐条写出与读取方式 | 可选实参为 null | 异常比较 |
| --- | --- | --- | --- |
| P1 · 1 | 收完 stdin 再处理，各答一行 | `approval=null` 走没有审批服务的路径 | 未开启；捕获异常含名字与消息 |
| P2 · 2 | 同 P1 | `allow/deny=null` 不传该字段，另保留显式空名单 | 未开启；捕获异常含名字与消息 |
| P · 3、side | 收完 stdin 再处理，各答一行 | 当前域未设可选实参，默认参数路径无此项 | 未开启 |
| P4 · 4 | 主扩展点探针同 P1；普通身份探针用 readline，各答一行 | 两个域都无可选实参 | 两份配置均未开启；身份探针会把异常转为字符串 |
| Q · 5、7、8 | readline 按输入逐条处理，各答一行 | 当前域无可选实参 | 未开启 |
| R · 6、9–52 | 无单元独立域配置。使用进程、组件、Host、浏览器或预先完成的录制。录制文件的落盘与 smh 标准输出的 flush 是两件事 | 不能据此判定生产可选实参省略；转换 cases 时逐字段核对 | 共享 cases 配置未显式开启。逐案的状态码断言需保留，协议异常另做类别核对 |

## 规格、共享模型与变异的迁移顺序

1. **固定依据，再写独立 judge。** 优先审 U1 的 Q1/Q2、U2 的 Q4/Q5、U3 继承的早拒绝/迟拒绝、U4 的 Q3，再处理 side 的无快照情形。保留每个读法。对同一前提比较可接受输出集合，标出更难满足的一种。若两个集合互不包含，记录待问的具体分歧。特别是 U1 的严格读法限制是否询问未知工具，现有生产证书使用 late 语义。不能用 late 的证书推出严格读法成立，更不能预先保证严格 judge 在修复版零拒绝。遇到结论改变须停下复核。[关卡规则](../../spec/gate/unit1-gate.md) · [可见性规则](../../spec/gate/unit2-visibility.md)
2. **分别检验模型准确性与代码合规性。** 域单元可把同一输入、实际回答交给独立规则谓词，再与手译模型逐字段对照。普通值用 `serveSpec`，实现可能抛异常时用 `serveJudgeExcept` 比类别。有歧义的规则仍保留两个模型/规格变体。跨输入的单调、交换、重启幂等性质须把成对轨迹一并输入，或保留 Lean 全称定理及单独的真实样例。仅比较 `actual == predict(input)` 无法检出模型与实现同时违反文档的情况。
3. **已有 cases 与系统测试各司其职。** 审批共享入口已用 `Smh.serveMachine`。录制检查会现场生成 smh cases 配置。后续优先归并可完整编码的队列、审批、卡片、重试等事件。杀进程、并发先后、浏览器渲染、文件描述符、网络连接等必须保留真实探针，以真实观察作 cases 或交给同一 Lean judge。不能让模型给自己生成“实测”输出。共用数据时记录单元、基线、场景、输入序列、每步观测及观测不到的字段。完整投影、局部投影与仅观察事件的精化分别沿用现有覆盖分类。[共享回放](../../lean/model/Replay.lean) · [生成 cases 的检查](../../evidence/shared/check-recorded-cases.py) · [专项组件入口](../../evidence/shared/check-component-diffs.sh) · [信任基础](../TRUST-BASE.md)
4. **变异采用相同输入和观察字段。** 按单元先跑未变异的两版，再分别跑仅模型、仅规格（显式 `--semantics ""`）、两者同时开启。真实修复样本须记清基线和补丁方向。一般性的“反向检查通过”不足以归入“只被模型／只被规格检出”。目前没有十项问题在同域及同基线上三路齐全的表。对可独立运行的生产 TS 源码做 `mutate --source`。真实进程/浏览器用对应临时构建和专项回归，区分不适用于直接源码变异的外部效果。存活项分别记录未到达、到达但未观察到差别、到达情况未知。只有独立论证才能写等价。例如 U3 第 649 行改变可枚举性的历史变异属于到达而存活。旧数字有具体工具版本与日期，不能移作 `a1f8d71` 的新结果。[变异记录](../LEAN-MODEL-COVERAGE.md) · [单元 3 报告](../history/gate/unit3-ptc.md)
5. **最后再登记门槛和更新数字。** 在各单元配置稳定后，把 trace check 和可执行的 judge 加入总入口，再按实际报告更新中英文方法、网页与性质计数。当前 `check.sh` 执行共享精化、性质登记、证书、录制和组件差分。独立 Web/变异套件的历史成绩应保留运行口径。现阶段没有新增定理、judge 拒绝或结论变动的测量结果。

## TypeScript 到 Lean 的翻译工具

本轮依照固定版本的 G: Translation tools，检索了 `TypeScript to Lean 4 translator LemmaScript lsc gen lean documentation TypeScript await throw` 和 `transpile TypeScript JavaScript to executable Lean 4 TypeScript to Lean compiler verified TypeScript GitHub Lean backend`，并核对工具作者的文档/仓库。现有 53 个单元的模型是手写翻译。未在项目配置或生成脚本中找到使用下列翻译器的记录，本机 PATH 也没有 `lsc` 或 `thales`。从实测数据生成 Lean 观测表属于录制证书。

| 工具 | 查到的能力及限制 | 对本项目的判断 |
| --- | --- | --- |
| LemmaScript | `lsc gen --backend=lean` 可生成 Lean 定义，需要其库及注解。输入是 TypeScript 子集，数值抽象和可执行纯函数的范围须逐例核对。smh 的工具说明还特别指出其对 `throw`、`await` 的限制。[支持的子集](https://docs.lemmascript.org/subset/) · [Lean 后端](https://docs.lemmascript.org/spec-lean/) | 找到，尚未在本仓库试译。值得试一个真实纯判定函数；不能据工具说明认定它能翻译有异常及异步生命周期的生产管线。 |
| Thales | 作者提供 TypeScript 安全子集到 Lean 的 CLI，生成文件依赖运行库。支持的输入与完整的 JavaScript/Node 执行环境有明显边界。[项目及 CLI 说明](https://github.com/jessealama/thales) | 找到，尚未在本仓库试译。同一纯函数可作第二个候选；Host 的异步 I/O 仍须保留生产执行。 |

此次限于盘点。若进入试译，选定并固定一个**真实生产函数**，核对工具版本、语言子集、数值与异常表示，确认生成的 Lean 在项目工具链可计算、可由 `Smh.serve` 调用，审计公理及依赖，然后在同域与生产 TypeScript 差分。任何一步缺证据，都应记为该函数未通过试译。此次没有安装或运行这两个翻译器，也没有基于试译结果替换现有模型。
