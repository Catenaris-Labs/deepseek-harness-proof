# 已确认问题 · 内部记录

下述记录以 DeepSeek Harness `2e39e70496aa02986ca6a820c5d497e816b69d7e`（`0.2.2-rc.5`）为复查基线。复现命令从本仓库根目录运行，`upstream/` 使用该版本的干净检出并已安装依赖。工具链和固定的 smh 版本见[根目录复现说明](README.zh-CN.md#复现)。每条基线先在未应用对应修复的版本上运行。

## 内部审阅 · 10 项候选的上报顺序

以干净的 `2e39e70` 为准，前 7 项都独立复现，并在只应用对应补丁后通过回归。第 8 项在两步使用不同调用 ID 时也满足这个标准。第 9、10 项保留为分页回归。建议先审单元 21 和 31①，分别涉及已受理任务丢失、已执行工具的会话日志无法正常读回。

| 顺位 | 单元与现象 | 基线、修复证据与建议 |
| --- | --- | --- |
| 1 | 21 · 已领取任务在 Host 崩溃后丢失 | 去重记录让同 ID 重试返回 `accepted: true`，但原任务已出队，尚无对应用户消息。单补丁恢复原请求 ID 和消息 ID，任务恰好执行一次，真实 Host 回归 5/5。建议单报。 |
| 2 | 31① · 同批重复调用 ID 损坏日志的可读性 | 两个工具体都已执行，正式读取器随后拒绝读取会话。单补丁在执行前拒绝整批，日志可读，Chrome 5/5。建议单报。 |
| 3 | 25 · 旧版本链接返回新文件字节 | 已授权用户在文件被替换时收到旧 URL、200、新字节和不可变缓存指令。单补丁让浏览器转向与字节哈希相符的新 URL，Chrome 1/1、路由测试 24/24。按版本与缓存一致性单报。 |
| 4 | 31② · 同轮分步复用调用 ID，第一张卡消失 | 日志有两条结果，页面和刷新后仅显示第二步。独立 Web 补丁恢复两张卡，Chrome 2/2。建议与下一项合报，保留各自的最小复现。 |
| 5 | 30 · 跨轮复用调用 ID，新结果出现在旧轮 | 旧轮取消、新轮成功，页面把新值放在旧轮位置。单补丁恢复两轮各自的卡片，Chrome 5/5。 |
| 6 | 23 · 崩溃时待批审批缺少审计终态 | 旧批准被拒绝，工具没有执行；落盘的审批申请一直缺决定。独立补丁按原 ID 补一次 `cancelled`，Chrome 2/2、恢复套件 33/33。按审计缺口单报。 |
| 7 | 4 · 可信进程内插件可使执行与审计不一致 | 原日志记录 `echo`，实际执行 `other`。单补丁消除了 smh 256 组中的全部 170 组差异。上报时写明可信插件前提，修复结论限于对 `name` 和 `arguments` 的普通赋值。 |
| 8 | 34 · 未启动卡缺工具名和参数 | 两步使用不同 ID 时，原版第二张卡缺字段，单补丁恢复 `unit32_probe / ARG_FRESH`，刷新也正确。建议用此场景单报。同 ID 时还会合卡，单补丁甚至显示第一步参数，关联 31②。 |
| 9 | 35 · 单独补入声明后未启动卡没有更新 | 原版在声明与结果同页时已缺字段，单打 35 也无改善。含 34 的基线才能分辨补页时机的影响。建议作为 34 的分页验收用例。 |
| 10 | 36 · 单独补入声明时未知结果卡缺字段 | 原始单消息页有真实启动记录，第二步字段正确。遮住启动记录、只补声明的受控对照才出现字段缺失。单独移植 36 仍失败，完整回归仅在前序补丁链上通过。建议保留为回归用例。 |

23 与 31② 的“单补丁”指专为原提交整理并实测的独立版本。两份文件名以 `-standalone.diff` 结尾的补丁目前保存在本地，审阅分支仅收录本报告。上述顺序是针对这一固定提交的内部建议。下文保留各自的复现、补丁、回归和覆盖范围。

## 独立基线复核 · 单元 34、35、36 的冷恢复工具卡

三项各用一个新检出的 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。每份检出在零补丁、工作树干净时构建并跑 Chrome，再仅修改本项的一个 Web 实现文件，重新构建并复跑。同一轮的两步都复用同一调用 ID。这里的“完整历史”包括第一步的成功结果和第二步的恢复结果。原有 Chrome 用例和 Lean 判定器保留严格的两卡要求。

### 单元 34 · 完整历史中的未启动卡

| 调用 ID | 原版首次冷打开及刷新 | 仅应用 34 的卡片声明回填 |
| --- | --- | --- |
| 两步复用同一 ID（原用例） | 只有一张错误卡，显示“未启动”，工具名、参数为空。第一步成功结果没有自己的卡。 | 仍只有一张错误卡，显示 `unit32_probe / ARG_ALPHA` 和“未启动”。`ARG_ALPHA` 属于第一步，第二步声明的是 `ARG_FRESH`。刷新结果相同。 |
| 两步使用不同 ID（额外对照） | 两张卡均可见。第一张为 `unit32_probe / ARG_ALPHA / RESULT_ALPHA`，第二张显示“未启动”，缺名称、参数。 | 第一张保持原值，第二张显示 `unit32_probe / ARG_FRESH` 和“未启动”，刷新后逐卡相同。 |

不同 ID 的对照只改夹具发出的第一步调用 ID 及对应的预期，保留第二步 ID、工具、崩溃位置和产品代码。由此可以在原版独立复现“未启动卡缺名称、参数”，并独立验证 34 的修复效果。同 ID 轨迹还受 31② 的分步卡片合并影响，34 的单补丁不能通过整条回归。[原用例](unit34-unstarted-step/unstarted-step.e2e.ts) · [34 的 Web 补丁](unit34-unstarted-step/fix-unstarted-card-head.diff)

### 单元 35 · 未启动卡的分页

| Chrome 收到的历史 | 零补丁 | 仅应用 35 的步骤位置刷新 |
| --- | --- | --- |
| Host 按一条消息返回的原始首包，包含第二步声明、未启动结果 | 一张“未启动”卡，名称与参数均为空 | 相同 |
| 受控首屏仅显示结果，再只补第二步声明，暂缓第一步历史 | 声明到达后仍缺名称和参数 | 相同 |
| 从结果首屏一次补齐，或分两页补齐；恢复正常传输并整页刷新 | 最终都只剩一张“未启动”卡，名称和参数为空 | 相同 |

原版可以观察到字段缺失，而且声明与结果同页时也缺。35 的补丁只通知页面重新读取步骤数据，原版缺少 34 引入的声明回填。独立对照无法把缺字段归因于补页时机。此前在含 34 的基线上观察到的“同页正确、只补声明失败”，及应用 35 后的 2/2 通过，仍只适用于那条补丁链。[分页用例](unit35-paged-card/paged-card.e2e.ts) · [35 的 Web 补丁](unit35-paged-card/fix-paged-step-refresh.diff)

### 单元 36 · 结果未知卡的分页

| Chrome 收到的历史 | 零补丁 | 仅移植 36 的未知结果声明回填 |
| --- | --- | --- |
| Host 原始单消息首包，或真实补页同时带回第二步声明与启动 | 显示 `unit32_probe / ARG_FRESH`，状态为“结果未知” | 相同 |
| 受控地遮住第二步启动，只补第二步声明，第一步历史暂未送达 | 当下的未知结果卡缺名称和参数 | 仍缺名称和参数 |
| 保持启动被遮住，再载入第一步历史 | 唯一的未知结果卡仍缺名称和参数 | 唯一的未知结果卡改为 `unit36_first_probe / ARG_ALPHA`，借用了第一步的工具名与参数 |
| 恢复原始传输并整页刷新 | 只显示第二步的 `unit32_probe / ARG_FRESH` 和“结果未知”，第一步成功卡缺失 | 相同 |

在受控窗口内，原版能独立复现“只补声明时未知结果卡缺字段”。默认单消息页带有真实启动记录，第二步字段正确。对照仅在浏览器首包中用同一份日志的 `request/header` 占据第二步启动记录的序号，Host 的落盘历史和恢复结果的来源序号均保留。此前的 3/3 严格通过来自含 31②、35 等前序修复的检出。此次只移植 36 的回填逻辑，未能独立通过该回归。[分页用例](unit36-paged-unknown/paged-unknown.e2e.ts) · [原增量补丁](unit36-paged-unknown/fix-unknown-card-head.diff)

**补丁与读数。** 34 仅取原补丁的 `tool.ts` 实现段，35 仅取原补丁的 `location-index.ts` 实现段，二者均能原样应用。36 的原增量修改 34 才引入的函数，无法直接应用到原版。实测采用仅处理 `TOOL_OUTCOME_UNKNOWN` 的独立移植。下列命令从验证仓库根目录运行，三个路径各指向一份已经跑过零补丁回归的独立检出。

```sh
tool=packages/client/ui-chat/src/client/conversation-nodes/tool.ts
location=packages/client/ui-conversation/src/client/conversation/location-index.ts
p34="$PWD/unit34-unstarted-step/fix-unstarted-card-head.diff"
git -C "$u34" apply --include="$tool" "$p34"
git -C "$u35" apply --include="$location" "$PWD/unit35-paged-card/fix-paged-step-refresh.diff"
sed 's/TOOL_NOT_STARTED/TOOL_OUTCOME_UNKNOWN/g' "$p34" | git -C "$u36" apply --include="$tool" -
```

每次应用后重新运行 `pnpm run build:artifacts`，再用各单元的 `DSH_UNIT34_UPSTREAM`、`DSH_UNIT35_UPSTREAM` 或 `DSH_UNIT36_UPSTREAM` 指向对应检出运行 `run.sh`。三份工作树均与仅应用上述单文件改动的预期内容逐一核对。六次产物构建各通过 8 项检查，三份 Lean 规格均成功构建。严格 Chrome 回归在零补丁和单补丁上均为 34 **0/1**、35 **0/2**、36 **0/3**，首个失败断言均为完整历史应有两张卡，实际只有一张。

另行运行的 DOM 观测允许读出实际卡数，在完整历史加载完毕后展开实际存在的每一张卡，同时保留原有日志、分页内容及文件效果检查。表中的局部结果来自这些观测。34、35 的效果文件都只有旧 Host 的 `ARG_ALPHA`；36 有旧 Host 的 `ARG_ALPHA`、`ARG_FRESH` 各一次。以原 requestId 重试并再次重启后，三个单元均无额外工具执行。35、36 表中的「Host 原始首包」均指请求预算设为一条消息时 Host 实际返回的完整快照。结果先到、声明后补的顺序由测试夹具控制。[冷恢复与 DOM 读取](test-support/step-crash.ts) · [分页夹具](test-support/paged-cards.ts)

## 独立基线复核 · 单元 30 跨轮卡片、31② 同轮分步卡片

两项均在上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e` 独立复现。各用一份新检出，按锁文件离线安装依赖，核对提交号和空的 Git 状态，再构建 Host 和 Web。前后四次构建均通过全部 8 个步骤。每个 Chrome 用例都展开卡片读出内容，并在整页刷新后重复读取；每项另有使用不同 ID 的对照。

| 场景 | 零补丁：实时页面及刷新后 | 单个 Web 补丁：实时页面及刷新后 |
| --- | --- | --- |
| 单元 30，同一子会话跨两轮复用调用 ID | 旧轮已取消，新轮成功。四种复用轨迹都只显示一张成功卡，位置属于旧轮，内容为新轮的 `NEW_GOOD_VALUE`。独立 ID 对照正确显示两张。 | 旧轮卡为 `error`，展开有 `tool call aborted`；新轮卡为 `ok`，只含 `NEW_GOOD_VALUE`。spawn／fork 各覆盖旧工具退出前、旧激活已释放后两个唤醒时点，加上独立 ID 对照，修复前后各 5/5 符合各自预期。[用例](unit30-child-rewake/child-rewake.e2e.ts) · [实测补丁](unit30-child-rewake/fix-web-tool-card-turn.diff) |
| 单元 31②，同一轮分两步复用调用 ID | 两次调用均有可读的持久化结果。复用 ID 时页面仅显示第二步的错误卡 `RESULT_BETA`，第一步的成功卡缺失。独立 ID 对照正确显示两张。 | 第一步卡单独显示 `ARG_ALPHA / RESULT_ALPHA`，状态为成功；第二步卡单独显示 `ARG_BETA / RESULT_BETA`，状态为失败。每张卡都核对了原调用 ID、工具名和所在轮次。只选 `steps` 组，复用与独立 ID 两例在修复前后均为 2/2。[用例](unit31-same-turn-calls/same-turn-calls.e2e.ts) · [实测独立补丁](unit31-same-turn-calls/fix-web-tool-card-step-standalone.diff) |

**补丁基线。** 单元 30 的原补丁可直接应用。单元 31② 的[原增量补丁](unit31-same-turn-calls/fix-web-tool-card-step.diff)依赖单元 30 的匹配键和位置索引接口，无法直接应用到原版。独立版从原版直接引入按“轮号、步骤号、调用 ID”配对所需的 Web 代码，包含两种修复共用的定位逻辑。31② 的实测检出仅应用这一份补丁，没有先打单元 30，也没有改 Host 或应用同批重复 ID 修复。另跑聊天节点的根调用和嵌套调用归属用例，单元 30 为 1/1、31② 为 2/2。

**复核设置。** 在各自检出的 `apps/web/tests/` 临时暂存仓库原有用例，使用 `vitest.web.config.ts` 和对应的 Lean 判定器。单元 30 原版启用 `DSH_UNIT30_EXPECT_CARD_MERGE=1`，单元 31② 原版启用 `DSH_UNIT31_BASELINE=1` 且仅选择分步用例。修复版各用相同测试文件，关闭基线模式以严格核对两张卡。原版显示通过表示捕捉到预期错配。修复后把两份实测工作树分别与“原提交加记录中的一份补丁”逐文件核对。

## 独立基线复核 · 单元 31 同批重复 ID、25、23

三项均已在干净的 `2e39e70496aa02986ca6a820c5d497e816b69d7e` 上独立复现，且只应用各自对应的修复后通过回归。每项使用单独的新检出，在安装锁定依赖后核对完整提交号和空的 Git 状态，从源码构建，然后运行真实 Host 和 Chrome。原版与修复版共六次 `build:artifacts` 均为 8/8 通过。修复后用从原提交加单一补丁得到的 Git 索引逐文件比对实测工作树，三项均一致。正文中较早的累积补丁基线保留其原验证范围。

| 项目 | 零补丁实测 | 单一补丁回归 |
| --- | --- | --- |
| 单元 31，同批重复 `callId` | 同一批次声明两个相同 ID，正序、反序完成均观察到两个工具体执行，原始日志有两条结果，正式读取器均抛出 `SessionPersistenceCorruptionError`。两个独立 ID 对照可读。4 条 Chrome 用例符合基线预期。 | 仅应用 [Host 批次校验补丁](unit31-same-turn-calls/fix-duplicate-tool-batch.diff)。`A,A`、`A,B,A`、`B,A,A` 均在工具执行前整批拒绝，以 `INVALID_RESPONSE` 结束；失败尝试与终态可正常读回。加上两个合法对照，Chrome 5/5；直接工具执行器的重复批次定向用例 1/1。未应用 Web 卡片补丁，同轮分步场景未纳入。 |
| 单元 25，旧版本文件链接 | 已获授权的 owner 使用旧版本 URL 请求文件。元数据读取与正文读取之间替换同一路径后，原 URL 返回 200、新文件字节和 `immutable` 缓存指令。1 条 Chrome 用例准确命中原缺陷，Lean 拒绝这条观测。 | 仅应用[媒体版本补丁](unit25-revocation/fix-media-content-version.diff)。同一时序下旧 URL 返回一次不可缓存的 302，Chrome 到新 URL 收到 200 和新字节，独立计算的 SHA-256 与 URL 版本一致。Chrome 1/1，媒体路由 24/24。 |
| 单元 23，待批审批冷恢复审计 | 两条用例中，旧审批申请已落盘，重启后的只读视图、可写恢复后的日志以及再次重启均缺少原审批 ID 的决定。旧窗口批准被拒绝，旧工具没有产生文件效果。2 条 Chrome 基线均观察到预期审计缺口。 | 仅应用[审批审计独立补丁](unit23-approval-host-crash/fix-pending-approvals-standalone.diff)。原审批 ID 只补一条 `cancelled`，再次重启没有重复，已有决定保留；新审批凭自己的批准执行一次。Chrome 2/2，Session 恢复套件 33/33。 |

**单元 23 的补丁差别。** 仓库原有[累积版补丁](unit23-approval-host-crash/fix-pending-approvals.diff)在干净提交上不能直接应用。独立版保留审批事件类型、配对、冷恢复结算及对应测试和说明，调整了与单元 21 重叠的上下文，未引入收件箱请求恢复逻辑。以上回归针对这个独立版。

**复核设置。** 单元 31 将仓库中的 Chrome 用例暂存于对应检出的 `apps/web/tests/`，使用相同 Lean 判定器；原版启用 `DSH_UNIT31_BASELINE=1`，修复版使用默认严格断言，两轮均只选择 forward、reverse 同批用例。单元 25 使用 `DSH_UNIT25_UPSTREAM` 指向独立检出，以 `-t 'compares a versioned media GET'` 只选版本替换用例；仅原版设置 `DSH_UNIT25_EXPECT_VERSION_RACE=1`。单元 23 使用 `DSH_UNIT23_UPSTREAM` 指定检出，仅原版启用 `DSH_UNIT23_EXPECT_APPROVAL_GAP=1`。原版用例显示通过，表示断言捕捉到了指定缺陷。

## 1. 工具执行与审计记录不一致

### 触发条件与最小复现

需要已加载的**可信进程内插件**能访问工具执行对象。验证使用两个只返回文本的本地测试工具 `echo` 和 `other`，经过真实 `ctx.tools.execute()`。只启用 `tools/execute` 包装层的改名测试，其余扩展点保持原样，然后提交一次 `echo` 调用。该路径要求插件代码参与，测试没有使用外部用户或模型输入取得插件权限。[单元 4 测试](unit4-args/probe.ts)

```sh
(
  cd unit4-args
  ../upstream/node_modules/.bin/tsx --tsconfig ../upstream/tsconfig.json probe.ts <<'EOF'
{"id":1,"input":{"pre":"keep","guard":"keep","wrapper":"replaceName","post":"keep"}}
EOF
)
```

### 预期与实际

| 观察点 | 预期 | `2e39e70` 的实际结果 |
| --- | --- | --- |
| 原始调用和 `tool/call` 日志 | 记录 `echo` 和参数 `hi`。 | `loggedTool` 为 `echo`，`loggedText` 为 `hi`。 |
| 实际执行 | 成功执行时应使用原来的 `echo` 和原参数。改写被拒绝时，可以返回失败且不执行工具。 | `executedTool` 为 `other`，参数仍为 `hi`，调用返回成功。 |
| `tools/result` 观察者 | 调用身份与会话日志一致。 | `observedTool` 为 `other`，与会话日志里的 `echo` 不一致。 |

`createExecution` 创建的是普通 JavaScript 对象。TypeScript 的 `readonly` 不限制运行时重新赋值。原参数的对象内容已深度冻结，但整个 `arguments` 属性仍可被替换。同样可重新赋值的 `name` 属性会让分派使用另一个已注册工具。包装层发生在策略、审批和守卫之后，所以当该路径有审批时，实际执行的调用可以偏离已审查的调用。[详细结果](unit4-args/REPORT.md)

### 修复与回归

[修复补丁](unit4-args/bugs/fix-freeze-identity.diff)在创建执行对象时，把 `name` 和 `arguments` 两个属性设为不可写。用 smh `67df033` 穷举的 256 组用例中，原版有 170 组违反规格。补丁使这 170 组差异全部消失，smh 判为 `fixes-known`。测试覆盖这两个属性的普通赋值，其他调用身份字段未纳入本次验证。

```sh
(cd unit4-args/lean && lake build)
../semantic-modeling-harness/bin/smh mutate unit4-args/smh.json \
  --patch unit4-args/bugs/fix-freeze-identity.diff \
  --baseline unit4-args/baseline.json
```

## 2. Host 冷恢复丢失已领取但尚未录入的请求

### 触发条件与最小复现

向真实 `dsh web` Host 提交一条普通队列消息。测试在 `inbox.claim` 已取走该消息、尚未写入对应 `user/message` 时暂停 Host，刷盘后发出 `SIGKILL`。用相同会话数据目录启动新 Host，以同一个 `requestId` 重试。再发一条新消息唤醒会话，检查原消息 ID 是否还在待办队列、持久化用户消息和后续模型输入中。[检查点](unit21-host-crash-recovery/crash-barrier.mjs) · [真实 Host 用例](unit21-host-crash-recovery/host-crash-recovery.e2e.ts)

```sh
(cd upstream && pnpm run build:artifacts)
DSH_UNIT21_EXPECT_CLAIM_LOSS=1 \
  ./unit21-host-crash-recovery/run.sh -t 'recover a claimed prompt'
```

这个基线命令只选中领取窗口。测试通过表示成功复现请求丢失，Lean 判定器对实测行为给出 `reject`。

### 预期与实际

| 观察点 | 预期 | `2e39e70` 的实际结果 |
| --- | --- | --- |
| 冷恢复后的队列 | 以原 `requestId` 和消息 ID 恢复尚未录入会话的消息。旧轮次有明确的 `interrupted` 终态。 | 旧轮次结束为 `interrupted`，恢复后的待办队列为空。 |
| 同 ID 重试 | 返回已有受理结果且不重复入队，原消息仍可处理。 | 返回 `accepted: true`，原消息没有重新入队。 |
| 后续唤醒 | 原消息只写入一条 `user/message`，只触发一次对应的模型请求。 | 模型只收到新提交的唤醒消息，原任务从未执行。 |

### 为什么会返回 `accepted: true`

1. 初次受理把消息写入 `agent/inbox/spliced` 的 `inserted`，消息携带原消息 ID 和 `source.rpcId`。随后 `inbox.claim` 通过另一条 splice 从待办投影删除它。崩溃时，这两条记录均已落盘，对应的 `user/message` 尚未出现。[领取代码](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/agent-loop/src/inbox.ts#L108)
2. 原版冷恢复可以关闭中断的轮次，但没有把这一类未完成领取还给队列。回放入队和出队记录后，待办队列为空。[原版冷恢复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/session/src/repair.ts#L53)
3. `hasPromptRequest` 从历史中的入队记录和 `user/message` 重建受理索引。它从原入队记录找到 `source.rpcId`，因此同 ID 重试命中去重分支，直接返回 `accepted: true`，不会调用 `agent.followup`。这份回执只确认曾经受理，队列和用户消息历史里都没有可继续处理的原任务。[重试分支](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L348) · [受理索引](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/commands.ts#L392)

### 修复与回归

[修复补丁](unit21-host-crash-recovery/fix-claimed-prompt.diff)在结束中断轮次前，把已领取但尚未写入 `user/message` 的消息放回原队列，沿用原消息对象。已经录入会话或显式取消的输入不会被恢复到队列。若恢复记录只写入一部分，下一次恢复会识别已还回队列的消息，避免重复插入。旧版本已经写下 `turn/end` 的历史丢失记录不会被重新激活。

```sh
git -C upstream apply ../unit21-host-crash-recovery/fix-claimed-prompt.diff
(cd upstream && pnpm run build:artifacts && pnpm run build:check)
./unit21-host-crash-recovery/run.sh --reporter verbose
```

修复后五个真实 Host 用例均符合 Lean 规格。领取窗口保留原 `requestId` 和消息 ID，原任务只产生一条 `user/message` 和一次模型请求，处理完后再重试同一个 ID 也没有增加请求或日志。工具副作用发生前后崩溃，若只有 `tool/call` 落盘，仍返回 `TOOL_OUTCOME_UNKNOWN`。真实 Bash 没有自动重跑，已落盘结果保留原调用归属。Session 和 AgentLoop 的 114 个定向测试通过。[基线结果](unit21-host-crash-recovery/REPORT.md) · [修复后结果](unit21-host-crash-recovery/FIX.md)

## 3. Host 崩溃后，已落盘的待批审批缺少终态

**最小复现** 启动真实 Web Host，在 Native Bash 提权审批待批时截住旧 Chrome 窗口发出的允许答复。等 `approval/asked` 刷盘后强杀 Host，沿用原地址和会话目录启动新进程。检查冷历史与实际 JSONL，再从原浏览器上下文重投同一答复。[用例和运行命令](unit23-approval-host-crash/REPORT.md)

**预期** 原审批 ID 有一条明确的 `approval/decided: cancelled`，旧批准不能执行旧工具，也不能批准下一轮的新请求。**实际** 旧答复如预期被 Gateway 拒绝，原工具无文件效果。旧轮次以 `interrupted` 结算，工具结果是 `TOOL_OUTCOME_UNKNOWN`，但原 `approval/asked` 在只读视图和写入后的日志里均没有配对决定。新轮次的审批只有自己的允许按钮能放行，实测写入一次。[规格](unit23-approval-host-crash/RULES.md)

**修复** 冷读取和可写恢复使用同一补全逻辑，在关闭中断轮次前为未配对的 `approval/asked` 按原 ID 追加一次 `approval/decided: cancelled`。已落盘决定保持原样。若修复事件只写入一部分，下次恢复会识别其中已落盘的取消决定。旧版已经关闭轮次的历史缺口不回填。[修复补丁](unit23-approval-host-crash/fix-pending-approvals.diff)

**回归** 14 条 Lean 定理编译通过，其中新增四条针对审计日志的定理。两个真实 Chrome 用例各强杀 Host 两次，确认旧审批仅补一条取消决定，原有批准记录及文件效果保留。旧窗口答复仍被拒绝，新的审批只凭自己的批准执行一次。Session、fork、AgentLoop 恢复和审批服务的 140 个定向测试通过。[回归结果](unit23-approval-host-crash/REPORT.md)

## 单元 25 · 会话授权撤销与文件版本一致性

在 `2e39e70` 的 macOS Web Host 和 Chrome 上控制了四种交错。修复前，Lean 模型的 10 条定理编译通过。原实现的严格规格下，三条 Web 用例符合模型，一条给出了文件版本一致性的反例。[Lean 模型](unit25-revocation/lean/Unit25.lean) · [Web 用例](unit25-revocation/revocation.e2e.ts)

| 检查点 | 实际结果 |
| --- | --- |
| 撤销后的新请求 | 同一查看者在撤销前可以读取附件和共享会话历史，也能订阅后台任务。撤销后重新请求附件、历史或任务输出订阅，均收到 HTTP 403 和 `viewer-not-authorized`。 |
| 附件已读入 Host，尚未返回查看者 | 在附件存储读出真实字节后暂停，撤销授权并恢复调用。LiveShare 取消了待返回的答复，查看者只收到失败响应，未收到附件字节。测试转发器按生产隧道的异常映射返回 HTTP 500 和 `viewer-read-failed`。owner 随后仍能读到原附件。 |
| owner 的文件下载已经取得字节快照 | 在下载卡片的文件读取完成、响应尚未交给 Chrome 时，撤销查看者授权并以另一个普通文件原子替换同一路径。已开始的下载保存旧字节，再点同一卡片下载得到新字节。 |
| owner 已启动的 Bash 后台任务 | 撤销前查看者收到 `U25_RUN`。撤销后旧订阅轮询返回 HTTP 404，新订阅返回 HTTP 403。任务仍处于运行中，放行后以同一 Job ID 正常完成，退出码 0。owner 收到 `U25_RUN` 和 `U25_END`，效果文件只有一次写入。 |

**旧版本链接的另一个时序。** owner 用同一个带 `v` 参数的链接发起新 GET，请求绕过浏览器缓存。Host 已核对旧版本号、尚未读取文件字节时，同一工作区的同一路径被原子替换。Chrome 最终地址仍含旧版本号，收到 HTTP 200、新文件的完整字节及 `immutable` 缓存指令。随后从无版本链接重新请求，Chrome 得到新的版本号和新字节。由此可见，已读入内存的快照可以稳定完成，而版本检查和读取之间发生替换时，旧版本 URL 仍可返回新内容。Lean 按“版本号与响应字节对应”这条规格拒绝了该观测。这条差异由已获授权的 owner 读取同一路径时观察到。[媒体路由](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/media-references.ts)

测试使用真实 LiveShare Host 读取服务、Gateway、本地文件系统及 Bash 任务。测试夹具提供查看者凭据、分享授权变更和读操作暂停点。外部 Relay/SSO 的传播延迟、已经到达浏览器的部分响应体、客户端缓存的后续复用、查看者发起的任务均超出本轮实测范围。本地检出保留单元 21 和 23 的冷恢复补丁。

严格验证运行 `./unit25-revocation/run.sh --reporter verbose`。在未应用媒体补丁的构建上复核旧基线运行 `DSH_UNIT25_EXPECT_VERSION_RACE=1 ./unit25-revocation/run.sh --reporter verbose`，该模式要求版本用例观察到旧 URL 返回新内容，并要求 Lean 明确拒绝该观测。

先前的附件用例只把 HTTP 403 识别为拒绝，误将待返回答复记为未拒绝。此次复核检查了生产读取服务抛出的取消原因和响应体，并确认查看者收到的只有错误，没有附件内容。

### 媒体版本修复与回归

媒体路由先按大小上限读取文件，复制出本次响应的字节快照，用该快照的 SHA-256 构造 `v`。只有请求中的版本号匹配该摘要时，GET 才从同一快照返回 200。版本不匹配时，Host 返回无正文的 302，指向这次读到的内容版本，且设置 `private, no-store`。旧格式链接到达 Host 时也走这条重定向路径。HEAD 用同一规则确定版本和长度，因此也需要读文件。首次访问未带版本的链接，重定向前后各读一次。[本地补丁](unit25-revocation/fix-media-content-version.diff)

新增两条 Lean 定理。第一条证明，对任意字节快照，模型返回正文当且仅当请求版本等于该正文的摘要、正文等于该快照。第二条证明，当新旧内容摘要不同时，旧链接遇到新快照只能产生无正文重定向，新链接可以返回新内容。模型将摘要函数作为参数，第二条以这两个内容的摘要不同为前提。[证明](unit25-revocation/lean/Unit25.lean)

修复后 12 条 Lean 定理编译通过。真实 Chrome 在原替换时序下观察到旧版本请求返回 302，最终 URL 为新版本，HTTP 200 正文为替换文件的完整字节。测试独立计算新旧正文的 SHA-256，与相应 URL 的版本号逐一相等。单元 25 的四条严格回归、单元 24 的两条 Web 授权回归、媒体路由的 24 个定向用例均通过。定向用例还覆盖提供方元数据保持不变且新旧内容等长时的替换。该验证覆盖到达 Host 的请求，升级前已进入浏览器私有缓存的旧响应未做迁移。[Web 回归](unit25-revocation/revocation.e2e.ts)

## 单元 30 · 子会话跨轮复用 callId 时 Web 工具卡片合并

在基于 `2e39e70` 且含单元 21、23、25 补丁的本地 Web 构建复查。最小用例使用父会话派生的一个本地 spawn 子 agent，在工具体内点 Stop，原子会话再次提交任务，让新轮请求同名工具并复用旧 ID。旧工具在收到取消后返回一个独有标记，新工具返回另一个标记。严格回归可运行 `./unit30-child-rewake/run.sh`。[测试和范围](unit30-child-rewake/REPORT.md)

**修复前。** 子会话日志中，旧轮已有取消结果，新轮已有成功结果。由于聊天节点只按调用 ID 组装，四条复用轨迹在实时页面和刷新后都只显示一张成功卡，挂在旧轮，展开却是新值。换用独立 ID 的对照显示正确。子模型与父完成通知的结果归属正确。

**修复。** Web 聊天在每个会话内用轮号和原始调用 ID 配对，工具卡展开时仍使用原始 ID。补丁包含跨轮复用根调用和嵌套调用 ID 的分页回放测试，已校验能直接应用于 `2e39e70` 的对应文件。[本地补丁](unit30-child-rewake/fix-web-tool-card-turn.diff)

**证明。** 新增两条定理，单元 30 共 7 条通过 Lean 编译。对任意两个不同轮次，写入后可分别取回各自的卡片。对同一会话复用同一 ID 的取消、成功序列，按两轮读取必得旧轮取消卡和携带新值的新轮成功卡。Chrome 的两次观测分别与从持久化结果生成的卡片列表比较。[Lean 证明](unit30-child-rewake/lean/Unit30.lean)

**修复后。** 真实 Host 和 Google Chrome 严格回归 **5/5 通过**。spawn、fork 各覆盖旧工具尚未退出和旧激活已释放两个唤醒时点，另有一条独立 ID 对照。每例在实时和刷新后均有两张卡片，旧轮为 `error`，展开有 `tool call aborted`；新轮为 `ok`，展开只见新值 `NEW_GOOD_VALUE`。五例共 10 份页面观测通过，30 份反向观测全部被 Lean 拒绝。另有 2,555 项客户端测试及一条长会话 Chrome 回归通过。实测范围为标准 Web 聊天视图和本地子 agent，同轮复用 ID 与其他视图另行验证。[回归代码](unit30-child-rewake/child-rewake.e2e.ts) · [结果与复核命令](unit30-child-rewake/REPORT.md)

## 单元 31 · 同一轮内的重复工具调用 ID

**复现。** 在 `2e39e70` 加单元 21、23、25、30 补丁的标准 Web 构建中发一条用户消息。让同名工具 A、B 用不同参数复用同一 ID，A 成功，B 返回不同的错误标记。分别在同一步骤一起声明两次，以及在第一步结算后于第二步再次声明。修复前的严格复核命令为 `DSH_UNIT31_BASELINE=1 DSH_UNIT31_STRICT=1 ./unit31-same-turn-calls/run.sh --reporter verbose`。[六个场景及对照](unit31-same-turn-calls/REPORT.md)

**卡片。** 预期两个已执行调用各有自己的结果卡。三条复用 ID 轨迹在真实 Chrome 都只剩 B 的错误卡，实时和刷新后均看不到 A 的成功卡。同批正、反序完成时剩余卡的工具名字段为空，跨步骤时还有工具名。单元 30 的卡片键在同一轮内仍会冲突。

**审计与读取。** 两个工具体均恰好执行一次，结果钩子和脚本模型收到正确的成功、失败值。原始 v4 文件内有两条结果，`sourceEventSeqs` 各指向自己的 `tool/call`。同批重复声明时，两种完成顺序都使标准读取器抛出 `SessionPersistenceCorruptionError`，原因是第一条声明未结算就再次声明同一 ID。分两步复用时标准读取成功。三条独立 ID 对照均可读回且显示两张卡。刷新观察使用原 Host，冷恢复及外部供应商对重复 ID 的处理未验证。

**同批重复的修复。** Host 在记录对模型可见的助手消息前检查整个批次的调用 ID。重复时只保存失败尝试的模型流，并以 `INVALID_RESPONSE` 结束轮次。直接工具调用入口同样在选择执行器前拒绝重复。Chrome 的 `A,A`、`A,B,A`、`B,A,A` 三例均未进入预执行钩子、工具体或结果钩子，正式接口可读回原始失败尝试和终态。实时和刷新后的页面都显示轮次失败。[Host 补丁](unit31-same-turn-calls/fix-duplicate-tool-batch.diff)

**分步复用的修复。** 聊天卡片在会话内使用轮号、步骤号和调用 ID 配对。同轮两步复用同一 ID 的 Chrome 用例中，第一张展开为 `ARG_ALPHA` 和成功结果 `RESULT_ALPHA`，第二张为 `ARG_BETA` 和错误结果 `RESULT_BETA`。整页刷新后两张卡仍逐项对应。三个独立 ID 对照也通过。[Web 补丁](unit31-same-turn-calls/fix-web-tool-card-step.diff)

**验证范围。** 新增 4 条 Lean 定理，覆盖整批拒绝、原历史可回放、合法批次保序和分步复用时各自显示结果。单元 31 共 9 条定理通过编译，严格 Chrome 回归 7/7 通过。单元 30 跨轮回归 5/5、长会话分页 Chrome 回归 1/1、相关包测试 3,335 项全部通过。两份补丁均已校验能应用于 `2e39e70` 加单元 30 补丁的对应文件。本次验证的是新会话，既有损坏日志的修复和 Host 冷重启不在此次范围内。[Lean 定理](unit31-same-turn-calls/lean/Unit31.lean) · [回归结果与复核命令](unit31-same-turn-calls/REPORT.md)


### 单元 32 · 修复后的真实 Host 重启复核

两条回归均在轮次终态刷盘后杀掉测试 Host，等待进程退出，再以新 PID 从同一目录启动。冷读接口返回的完整事件序列与原始落盘日志相等。第一例在原会话重新提交任务，合法复用刚被拒绝的 ID，新 Host 仅执行一次新工具并完成第二轮。第二例用全新 Chrome 上下文恢复同轮分两步的两张卡，第一张为 `ARG_ALPHA / RESULT_ALPHA` 成功，第二张为 `ARG_BETA / RESULT_BETA` 失败。刷新后逐卡相同，恢复期间没有新模型请求或工具执行。5 条 Lean 定理通过，2 条真实回归通过，6 份反向观测被拒绝。此复核限于终态已落盘的历史。[报告与复核命令](unit32-call-restart/REPORT.md)

### 单元 33 · 同轮第二次工具已执行、结果尚未落盘

同一轮分两步复用同一个 callId。独立文件记录旧 PID 各执行一次，第二次工具已成功返回 `RESULT_FRESH`。进程被 `SIGKILL` 前，JSONL 中有两个调用且仅有第一步的结果。新 Host 恢复后，第一张卡仍显示 `RESULT_ALPHA` 成功，第二张卡展开显示结果未知。合成的 `TOOL_OUTCOME_UNKNOWN` 引用第二个调用的事件序号，轮次以 `interrupted` 结束。Chrome 刷新后逐卡相同。用原 requestId 触发可写恢复并刷盘后再次重启，读回同一日志。两个新 PID 的工具执行数均为 0，模型服务也未收到新请求。4 条 Lean 定理通过，1 条真实回归通过，6 条反向检查均被拒绝。[报告与复核命令](unit33-interrupted-step/REPORT.md)

### 单元 34 · 同轮第二步已声明但工具尚未启动

第一步已完成，第二步在原生执行器入口暂停并刷盘。向旧 Web Host 发送 SIGKILL 时，JSONL 有两次同 ID 声明，只有第一步有启动和结果。恢复日志只为第二步补 `TOOL_NOT_STARTED`，没有借用第一步的调用来源。Chrome 首次打开及刷新后，第一张卡显示 `RESULT_ALPHA`，第二张展开说明尚未启动；第二张卡的工具名为空，未显示声明中的参数 `ARG_FRESH`。轮次终态为 `interrupted`，写入修复后再次重启仍读回同一日志。独立执行记录只有旧 PID 第一工具的一次，第二工具始终为零。4 条 Lean 定理、1 条真实回归通过，8 条反向检查均被拒绝。[单元 34 报告](unit34-unstarted-step/REPORT.md)

**卡片显示修复。** 在上述 `2e39e70` 加既有补丁的基线上，第二步同 ID 的声明已落盘，只有第一步有启动记录。预期展开两张卡能区分各自的参数；旧版严格回归观察到第一张完整、第二张缺少工具名和参数。Web 现在对没有启动记录的 `TOOL_NOT_STARTED` 结果，读取同一步最终声明中与 callId 匹配的工具名和原始参数，启动时间仍为空。真实 Chrome 在冷打开及刷新后，第一张均显示 `unit32_probe / ARG_ALPHA / RESULT_ALPHA`，第二张均显示 `unit32_probe / ARG_FRESH` 和未启动说明。只有旧 Host 执行了第一步一次。6 条 Lean 定理、10 条反向检查、单元 33 与 34 的真实 Chrome 回归、105 项客户端节点测试和构建检查通过。[补丁](unit34-unstarted-step/fix-unstarted-card-head.diff) · [复核命令](unit34-unstarted-step/REPORT.md)

### 单元 35 · 只补第二步声明时未启动卡仍缺名称和参数

在 `2e39e70` 加单元 34 及之前补丁上，真实 Host 生成同轮同 ID 的两步历史。第一步使用 `unit35_first_probe / ARG_ALPHA`，第二步是 `unit32_probe / ARG_FRESH`，仅第一步执行。测试让真实 Chrome 首屏只看到未启动结果，随后从 Host 补载历史。一次补齐，两张卡都正确。若只补第二步声明，期望此时即显示第二步名称和参数，实际仍为空。客户端已经用该声明的序号请求更早历史；放行更早页后两项才显示。重新打开 Host 原样返回的“第二步声明＋结果”页，卡片也能立即显示正确。同 ID 的第一步名称、参数和成功值均未串入第二张。自然一条消息预算本就包含声明和结果，结果先出现的窗口由测试传输层截取真实连续后缀形成。4 条 Lean 定理通过，2 条严格 Chrome 回归 1 通过、1 失败。本次未改产品代码，分步补载回归保留失败断言。[报告与复查命令](unit35-paged-card/REPORT.md)

**本地显示修复与复核。** 补回声明前后，第二步的结束边界相同，视图索引此前会复用旧步骤引用，已有工具卡错过这次数据更新。补丁在较早页面扩展了同一步的已加载历史时刷新步骤引用，结果卡由此重新读取该步的最终声明。修复后的两条真实 Chrome 回归均通过。只放行第二步声明并扣住更早一页时，第二张立即显示 `unit32_probe / ARG_FRESH`，仍是 `TOOL_NOT_STARTED`；补齐后，第一张仍为 `unit35_first_probe / ARG_ALPHA / RESULT_ALPHA`。两条轨迹中第二步执行次数均为零。4 条原有 Lean 定理和中间页严格断言保留，6 种反向观测均被拒绝。构建及类型检查通过，GUI 套件 14,163 项通过、1 项跳过。[修复补丁](unit35-paged-card/fix-paged-step-refresh.diff) · [复核报告](unit35-paged-card/REPORT.md)

### 单元 36 · 只补第二步声明时结果未知卡缺名称和参数

同一轮两步复用 `u33-reused`。第一步已记录 `RESULT_ALPHA`，第二步工具写入独立效果文件并返回 `RESULT_FRESH`，此时强杀 Host，第二个结果尚未落盘。重启后 Host 按第二个启动事件补写 `TOOL_OUTCOME_UNKNOWN`。在 `2e39e70` 加单元 35 及之前补丁上，Chrome 一次补齐历史或分开补入声明和启动记录均通过。第三例在浏览器首包用日志中的 `request/header` 占据启动事件的序号，再单独补入第二步声明，并暂缓交付第一步历史。预期第二张卡立即显示 `unit32_probe / ARG_FRESH` 和「结果未知」，实际状态正确、工具名和参数为空。这个窗口是受控对照。实测 Host 的常规补页会同时交付声明和启动记录。[复现、页边界与运行命令](unit36-paged-unknown/REPORT.md)

**本地修复与回归。** Web 对 `TOOL_OUTCOME_UNKNOWN` 复用既有的声明匹配规则。看不到启动记录时，从同一步中先于结果的同 ID 最终声明读取工具名与原始参数，保留错误码和结果内容，启动时间仍为空。相同的 4 条 Lean 定理和严格断言下，三条真实 Chrome 回归从 2/3 变为 3/3 通过。只补声明时，第二张即显示 `unit32_probe / ARG_FRESH` 和「结果未知」。加载第一步历史及刷新后，第一张仍显示 `unit36_first_probe / ARG_ALPHA / RESULT_ALPHA`，第二张保持自己的字段。每例的外部效果文件均只有旧 Host 的两行，每步各一次，重试原请求和两次重启均无额外执行。5 种反向检查全部被拒绝。构建与类型检查通过，GUI 套件 14,164 项通过、1 项跳过。[补丁及组件回归](unit36-paged-unknown/fix-unknown-card-head.diff) · [Chrome 回归](unit36-paged-unknown/paged-unknown.e2e.ts)

### 单元 37 · 调用身份的运行时只读边界

在 `2e39e70` 加既有补丁的 Web Host 上，真实 Chrome 对一个无副作用的 Native 探针分别批准、拒绝，工具体进入次数为 1、0。期望 `callId`、`agent` 和 `toolSet` 在回调中都保持只读。实测三项在最终通知前仍是可写属性，最终观察者收到的对象才冻结。两条正常轨迹的审批、实际执行与审计均能对应；常规审批日志没有工具集引用。对仅限测试探针的提前锁定对照，三字段写入均被拒绝，批准和拒绝的绑定仍成立。7 条 Lean 定理通过；4 条轨迹通过绑定检查，原样两例均未满足全程强制只读。尚未在未加锁的调用中把不同身份带入后续分派，未确认实际错批或跨 agent 执行。本次记录为单元 4 的身份字段契约复查，未提供产品修复。[规格、范围与复核命令](unit37-hook-identity/REPORT.md)

**三方证据复核。** 原样 Host 上携带替换后的 `callId`、`agent` 或 `toolSet` 继续分派的三个场景均未运行，因此改写后的审批对象、执行对象和日志归属均为待验证。下表记录本次在原样 Host 的正常批准轨迹 `u37-allow-stock` 上可独立核对的字段。

| 字段 | 审批请求 | 工具体 | 持久化审计 | Lean 三方判定 |
| --- | --- | --- | --- | --- |
| `callId` | `u37-allow-stock` | `u37-allow-stock` | 申请、调用和结果均关联该 ID，决定引用申请 ID，结果引用调用事件序号 | 一致 |
| `agent` | 请求携带 agent 引用 | 与请求中的引用相同 | 可定位会话，没有进程内对象引用 | 审批与执行一致，三方证据不足 |
| `toolSet` | 请求接口没有该字段 | 有工具集引用 | 没有该引用 | 三方证据不足 |

新增 Lean 定理 `same_requires_three` 证明三方判为一致当且仅当三个值均存在且相同。审批决定不携带工具集，所以政策阶段观测到的工具集不算作审批方的独立证据。既有 4 条 Host/Chrome 用例复跑通过。对观测副本单独改变工具体的调用 ID 或 agent，判定为错配；单独改变工具集，逐阶段检查能发现变化，三方判定仍为证据不足。[判定与定理](unit37-hook-identity/lean/Unit37.lean)

**原版源码复核。** 按 Git 提交 `2e39e70` 读取 Native 根调用路径。审批决定沿用申请的审批 ID 和会话。工具结果沿用批次中原模型声明的调用 ID，并引用对应启动事件的序号。审批读取请求中的 agent，工具批次把调用和结果写入其输入 agent 的会话，日志只提供会话归属。步骤工具集参与工具查找，审批请求和原生日志均无可独立核对的工具集标识。所查路径中未见一次完整的批前、执行时三字段相等检查。以上为静态结论，三个实际改写场景仍待验证。[逐字段来源与固定版本源码](unit37-hook-identity/REPORT.md#原版-native-根调用的字段来源)

**干净构建复核。** 在全新检出的同一提交上离线安装并构建，8 个构建步骤和 4 条真实 Host／Chrome 回归全部通过。对该工具的实际审批请求和磁盘读回的相关事件核对了字段。正常批准的 `callId` 三方一致。单元 37 现有 11 条定理，包括仅凭会话与调用 ID 无法对任意输入判定完整身份一致的证明。可信插件实际替换三个字段后的分派归属仍待验证。[基线与定理](unit37-hook-identity/REPORT.md#干净版本复核与日志判别能力)

**批准后改写的 Lean 结论。** 假设普通 Native 根调用已批准、工具体确已进入、结果按原批次正常落盘。改写 `callId` 时，同一会话内审批与落盘结果保留原 ID，工具体与两者冲突。改写 `agent` 时，即使会话相同也能判定审批与执行的引用不同；跨会话时先判定会话不同。改写 `toolSet` 时，完整步骤快照与执行快照不再绑定，审批与日志没有该引用，三方判定仍是证据不足。三条条件定理及抽象轨迹存在性均已构建验证，原版 Host 上这三种改写的实际可达性仍未实测。[定理及前提](unit37-hook-identity/REPORT.md#批准后身份变化的条件定理)

**审批与落盘能否证明工具体已进入。** 单元 49 从既有调用语义推出获准后进入工具体的充要条件，并证明仅凭审批答案、守卫执行数和结算错误无法判定是否进入。干净版本的 Chrome 对照中，两次均批准、结果均成功且文本相同。正常委托时工具体进入 1 次，包装器直接返回相同文本时进入 0 次。三个身份字段的条件定理仍需独立的工具体证据。单元 37 的 5 条 Web 回归通过。[对照与范围](unit37-hook-identity/REPORT.md#成功结算与工具体入口)

### 单元 38 · 本地后台 Job 的冷恢复范围

4 条真实 Host 用例均符合本地 Job 后端契约。停止轮次后，后台 Job 仍能输出。强杀 Host 后连续两次冷启动，原 Job ID 的注册、已落盘结算和已写入会话的输出仍可读；只有注册的历史继续显示缺少结算。实时列表为空，原 ID 无法继续跟随或停止。短尾段随默认完成通知落盘；运行中尚未交付的尾段和超过通知内联上限的尾段只在旧缓冲区可见。每例均只有原进程的一次执行。8 条 Lean 定理通过，每例 7 种反向观测均被拒绝。此项验证进程内生产者，外部子进程与持久化后端另计。[用例、证据及验证范围](unit38-job-host-crash/REPORT.md)

### 单元 39 · 日志撕裂与结果未知后的再次提议

普通 JSONL 和 Zstd 共 6 条真实 Web Host 用例通过。只读冷恢复未改动残缺文件。完整结果保留，残缺结果标为未知且引用原启动记录。再次提交原 requestId 没有调用模型或工具；新一轮受控模型再次提出相同操作时，每次审批策略生成独立申请。拒绝后仍只有一次写入，批准后共有两次，完整结果对照只有一次。6 条 Lean 定理构建通过，28 次反向判定均被拒绝。截断是对已停止 Host 的临时日志做的受控注入。[测试方法与范围](unit39-torn-result/REPORT.md)

### 单元 40 · 后台输出跨连接的缺失边界

真实 WebSocket 两例通过。原游标仍在缓冲区时，从该字节无重复续读；已被淘汰时，从当前最早可读字节续读且仅首帧标记 lossy。再次从末尾连接没有重复输出。增加两条真实 Chrome 用例后，还观察到浏览器自行从字节 4 续读，且仅在淘汰情形显示 earlier output dropped。协议和 Chrome 两组合计 4 例、5 条 Lean 定理、12 次反向判定通过。[结果和字节范围](unit40-job-follow/REPORT.md)

### 单元 41 · 长历史分页与实时消息

在真实 Chrome 分别让旧页先到、实时消息先到，两种中间态均符合各自到达顺序。两例最终显示的 58 条消息与重新打开的持久化日志逐条相等。2 条 Lean 定理构建通过，6 次反向检查均被拒绝。[Chrome 用例与范围](unit41-live-pagination/REPORT.md)

### 单元 42 · 供应商故障、停止与手动重试

真实 Host 三例通过。连接一直无正文的请求达到空闲期限后以 TIMEOUT 结束。先停止再到达的故障保留 aborted，先以 SERVER 结算后再停止保留 SERVER。两种失败都能通过新请求手动续跑，停止后不能续跑。重投原续跑 requestId 只受理一次。使用本地受控 HTTP 服务和生产适配器。5 条 Lean 定理、12 次反向判定及原项目 74 条相关测试通过。[观察与边界](unit42-manual-retry/REPORT.md)

### 单元 43 · 忽略取消的外部工具

实测生产 AgentLoop 取消后，独立 Node 子进程仍能完成后续文件写入。Host 等它结束才结算 ABORTED，轮次终止且没有新的模型请求。正常对照返回成功并继续下一步。两条用例通过，4 条 Lean 定理和 6 次反向检查通过。测试对象是最终会退出的外部进程。[观察与范围](unit43-external-stop/REPORT.md)

### 单元 44 · Node PTC 输出预算与运行期限

两种 Node 执行模式共 7 例通过。输出超额时截断显示，程序能继续调用宿主；超时后没有再发起宿主回调，下一次运行正常。在保留模式叠加紧预算时，错误说明占用输出预算，仍给出 timeout 和截断标志。3 条 Lean 定理、21 次反向检查通过。[报告与范围](unit44-ptc-budgets/REPORT.md)

### 单元 45 · 大文件下载

真实 Chrome 两例通过。配置 4 MiB 整文件上限时，恰好 4 MiB 的随机二进制文件只下载一次，与原文件逐字节相同；超过一个字节则明确提示保存失败且未产生下载。两边的原交付记录均保留。3 条 Lean 定理、6 次反向检查通过。[浏览器行为与配置](unit45-large-delivery/REPORT.md)

### 单元 46 · 断线、停止、崩溃与重复投递

两条真实 Host 轨迹都先断开 WebSocket，重投原请求并停止，再强杀及重启两次。停止已送达但结果未落盘时恢复为 interrupted 和 TOOL_OUTCOME_UNKNOWN；取消已落盘时保留 aborted 和 ABORTED。三次重投均未再次录入或执行。5 条 Lean 定理、8 次反向判定通过。[事件对应及结果](unit46-stop-crash-redelivery/REPORT.md)

### 单元 47 · 本机受控文件服务的交付

生产 SSH 文件提供器经本机管道连接实际 helper 子进程。在线用例的 Chrome 下载与 helper 源文件的 262,145 字节逐字节相同。取得元数据后关闭 helper 的用例显示保存失败，未下载 Host 仍可读的同名对照文件。追加使用系统 OpenSSH 客户端经回环 TCP 到临时服务端，两例各完成一次签名认证并启动指定 helper，在线和断线结果与管道组一致。3 条 Lean 定理、4 条真实 Chrome 用例、12 次反向检查通过。跨机网络及生产连接引导未测。[方法、证据与边界](unit47-helper-delivery/REPORT.md)

### 单元 48 · macOS 桌面交接

Host 通过系统发现并启动临时注册的 AppKit 文档接收器。无效交付索引返回 404，实际索引返回 204；独立应用随后读到原路径和完整 16,385 字节。1 条真实桌面交接用例、3 条 Lean 定理、3 次反向判定通过。覆盖 macOS 专用测试文件类型；应用选择请求通过 Chrome 的认证上下文发出。[报告与回执](unit48-desktop-handoff/REPORT.md)

### 单元 49 · 工具契约选择

本仓库把 chain 作为该版本的作用域规格，把 late 作为 Native 未知工具的拒绝时点。7 个不同的真实 TypeScript 输入与两项选择一致，并区分了备选读法。Hook 的合法变更与完整身份绑定另列为规范要求，新增父、根标识的绑定定理。6 条 Lean 定理构建通过。此项没有补齐原样 Host 上实际改写身份后的三方归属证据。[逐项判定与证据](unit49-tool-contract/REPORT.md)

### 单元 50 · Node PTC、代理与非回环地址

真实 Seatbelt 中的 Node PTC 直接连接本机私有网卡测试服务时收到内核拒绝；通过固定资源代理访问获准资源成功，两跳均收到一次请求；代理拒绝未列出资源，目的端没有收到请求。每例有 Host 正对照。3 条 Lean 定理、3 个真实工作进程用例及 9 次反向检查通过。[参考部署与边界](unit50-ptc-network/REPORT.md)

### 单元 51 · Node PTC 启动与回调准入

沙箱提供器不可用时没有启动进程或进入宿主回调。允许一个未完成回调时，同时发出的第二次没有进入；上限为二时两次均成功进入。实测记录两个 Seatbelt 启动命令中的老生代堆参数。追加检查 4096 字节的总预算：并发参数合计 4096 时均进入，4097 时第二个被拒绝；首个回调结束后再发同一参数可成功。6 条 Lean 定理、6 个生产运行时用例和 18 次反向检查通过。[故障注入与范围](unit51-ptc-admission/REPORT.md)

### 单元 52 · PTC 父子审批

真实 Chrome 下父程序与子工具分别申请一次工作区写入权限。拒绝父程序时没有子审批；批准父程序并拒绝子工具时没有文件；两者都批准才写入预期内容。每次答复前文件都不存在。两项审批有不同 ID，各自决定、调用 ID、父和根归属均能从落盘日志读回。3 条 Lean 定理、3 条 Chrome 回归和 9 次反向检查通过。[模型、用例与结果](unit52-ptc-child-consent/REPORT.md)

### Issue #1 剩余条目的本地验证范围

下表对应 issue 中保留的九个开放条目。运行使用固定版本及本仓库先前的本地补丁。Lean 定理约束模型中的所有相应输入，实测结论限于表内的配置与事件顺序。

| 议题 | 已取得的证据 | 结论边界 |
| --- | --- | --- |
| 执行与审计身份 | 37、49 区分审批、工具体及持久化记录的可见字段，干净构建的常规三方调用 ID 一致；52 补核父子调用归属 | 三种改写在已进入工具体并落盘条件下的归属已有 Lean 定理；原样 Host 上这些轨迹的可达性仍未实测 |
| 后台 Job 跨崩溃 | 38 的四次冷恢复区分已落盘的输出、结算与丢失的内存缓冲 | 内置 jobs-local 与进程内生产者；远程 Job 后端另计 |
| 日志尾部写入中断 | 39 覆盖普通与压缩日志、完整与撕裂结果、新提案重新审批 | 控制最后一次写入留下的字节；未进行物理断电 |
| 长历史与大输出 | 40、41 实测 Chrome 缓冲丢失提示、续读游标和翻页与实时流的两种顺序 | 在所测保留窗口和页面大小下逐条核对 |
| 供应商失败与停止 | 42、43 观察空闲超时、停止先后顺序、手动续跑、忽略取消后产生的文件效果；另测 OpenAI Responses 适配器收到 429 后只发一次 HTTP 请求 | 生产适配器对接本机 HTTP 服务；商用端点实际故障、无限期不退出的外部进程另计 |
| Node PTC 与网络沙箱 | 44、50–52 覆盖期限、截断、并发回调个数及字节数、沙箱不可用、真实 Seatbelt 网络限制与父子独立审批 | 代理固定到本机私有网卡资源；V8 堆配置已核对，进程 RSS 的硬上限未实测 |
| 文件交付 | 45、47、48 核对大文件字节、SSH 握手后下载与断线失败、macOS 桌面接收应用读到的内容 | 回环 SSH 与临时接收应用；跨机部署、Windows 与其他桌面应用另计 |
| 工具契约选择 | 49 将 chain 继承和 Native 分派阶段拒绝未知工具作为本仓库判据，列出 hook 允许的改动 | 这些是本仓库对固定版本的解释，上游尚未确认 |
| 跨阶段对应 | 46 对同一请求组合断线、重投、停止、崩溃和两次重启，磁盘标记始终一次 | 模型证明重复受理的不变量，实测覆盖两条结算边界；未证明任意 Host 轨迹均等价 |

## 附录 A · 上游讨论复查

以下结论来自 `2e39e70` 的 macOS Web/Chrome 复查，主模型和审核响应采用受控脚本。原帖涉及的旧版本、平台和时序仍按各条所列范围处理。

### #453 · 并发提权审批串单

- **原帖现象** Windows `0.1.0-rc.5` 的 Web 模式中，同一轮发出两个需要提权的工具调用，界面只显示一个待批项，点允许后有调用被中止。[上游讨论 #453](https://github.com/deepseek-ai/deepseek-harness/discussions/453)
- **复查结果** 未复现。两个真实 Bash 提权调用在受测版本逐个发起审批，按卡片分别批准后各写一次。另用两个并行测试工具让两个审批真正同时待处理，首个答复只影响对应调用，第二项独立完成批准或拒绝。[单元 9](unit9-web-approval/REPORT.md)
- **未覆盖** 原帖的 Windows 和旧版本、两个原生提权请求实际同时挂起时的调度、审批和 Host 取消的全部交错。

### #5885 · 后端仍待批，GUI 没有审批卡

- **原帖现象** `0.1.1-rc.2` 中，后端有待批请求，GUI 没有可点击的审批卡。刷新后卡片出现，批准后操作继续。原帖未说明卡片消失的具体触发时序。[上游讨论 #5885](https://github.com/deepseek-ai/deepseek-harness/discussions/5885)
- **复查结果** 未复现。分别在卡片显示前后断开 WebSocket，原生 Bash 和并行测试工具的待批请求均以原事件 ID 和调用 ID 重放，卡片恢复，批准后继续执行。单元 15 另验证了整页刷新和双窗口抢答，同一审批只结算一次。[单元 9](unit9-web-approval/REPORT.md) · [单元 15](unit15-approval-recovery/REPORT.md)
- **未覆盖** 原版 `0.1.1-rc.2`、原帖没有给出的 UI 状态和触发条件、Electron 或其他浏览器引擎，以及待批期间 Host 重启和跨登录身份。

### #10041 · 同轮切换 Auto review 后调用被错误取消

- **原帖现象** Windows Desktop `0.2.1-rc.2` 上，人工审批挂起时切到 Auto，随后七个调用均以 `ABORTED_BEFORE_DISPATCH` 结束。另一次日志记录了 shell 调用取消、移除 `ops_bash` 和 `pwsh`、`write` 报 `sessionProjections` 上下文失效，随后同轮调用恢复。[上游讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)
- **同轮切换** 未复现。原人工审批正常结算，两种受控审核时序中的后续调用共 14/14 次通过审核并执行。人工停止的对照中，挂起的调用按预期被取消。[单元 10](unit10-auto-review-switch/REPORT.md)
- **热重载** 通过生产插件管理器停用再启用，或由文件监听触发模块替换，均未复现后续误取消。卸载时挂起的旧审核被取消，卸载使原 Auto 会话进入文档规定的 Full access，重载后需显式重新选择 Auto。重载完成后的 10 次合法调用通过。[单元 11](unit11-auto-review-reload/REPORT.md)
- **工具移除与投影停用** 只移除工具时，仍可用的 `write` 和 `read` 共 6/6 次成功，已经移除且尚未分派的 Bash 返回 `UNKNOWN_TOOL`。主动停用 Host 的 `session-projection` 服务时，旧上下文的直接读取能产生原帖所述异常，正常工具结果中未出现该异常。挂起的写入被取消，轮次以 `aborted / disposed` 结束。[单元 12](unit12-tool-removal/REPORT.md)
- **未覆盖** 原帖的 Windows Desktop 版本、具体 `ops_bash` / `pwsh` 配置、实际模型供应商时序，以及导致投影上下文在原场景失效的触发条件。主动停用服务的实测结果是整轮结束，原帖第二次事故记录的是同轮后来继续执行。[单元 12](unit12-tool-removal/REPORT.md)

## 附录 B · 文档分歧与规格缺口

| 项目 | 文档与 `2e39e70` 的复查结果 | 未覆盖或待确认 |
| --- | --- | --- |
| 工具作用域是否继承（Q4） | Glossary 描述两层扁平作用域，限制仅过滤全局工具。工具子系统文档和实际代码都使用预设到 agent 的作用域链，agent 会继承预设的注册与限制。按 Glossary 建模时有 12,320 个用例与实现不一致。[Glossary](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/glossary.md#L13) · [工具文档](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L163) | 单元 2 覆盖全局、预设、agent 的三层模型以及无 `when` 的注册。更深的作用域链、条件激活和预设升级导致的换父尚未验证。[单元 2](unit2-visibility/REPORT.md) |
| 预设的 `allow` 能否挡住自己注册的工具被下级继承（Q5） | 子系统文档关于限制作用于「该作用域继承的工具」的表述有歧义，`view` 的 JSDoc 描述按整条链过滤继承项。实测预设 `A` 注册 `x` 并设空允许列表后，`A` 仍能看到 `x`，下级 agent 看不到。按 `A` 自有注册对子级也豁免的读法建模时有 542 个差异。[单元 2 规格](unit2-visibility/RULES.md) | 固定版本的生产调用点只在 agent 作用域设置限制。复现采用测试中显式对预设调用 `restrict`，未覆盖挂载这种限制的生产部署。文档应表达哪种规则仍待确认。[单元 2](unit2-visibility/REPORT.md) |
| 工具流水线中的 hook 能改什么（Q3） | 流水线概览说三个 waterfall 可以改写调用，工具子系统文档等处规定工具名和执行参数不可改。单元 4 在真实执行路径观察到可信插件可替换这两个字段，造成正文第 1 条的审计偏差。[流水线文档](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/tool-execution-pipeline.md#L6) · [单元 4](unit4-args/REPORT.md) | 哪些阶段和字段应允许合法变换仍待明确。回归验证了对 `name` 和 `arguments` 的赋值，未覆盖 `callId`、`agent` 等身份字段或 PTC 子调用的审计日志。[单元 4](unit4-args/REPORT.md) |
| 工具不可执行时是否仍需审批（Q1） | 文档未明确拒绝时点，代码注释保留对未知工具的分派阶段处理。Native 未知工具、PTC 直接调用未知名字、PTC 子调用目标中途不可见或被替换时，都观察到先进入策略或守卫，在仍准入时可触发审批，最终可能返回 `UNKNOWN_TOOL`。PTC 直接调用一个可见的普通工具时，执行器会更早拒绝。[管线代码](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L126) · [单元 1](unit1-gate/REPORT.md) · [单元 3](unit3-ptc/REPORT.md) | 产品是否希望为最终不可分派的调用弹出审批仍待确认。单元 3 的这组对照使用真实 PTC 执行器及脚本化运行时，未在真实 Node PTC 加 Web 审批组合上复查这条边界。[单元 3](unit3-ptc/REPORT.md) |

## 附录 C · #10041 的 `0.2.1-rc.2` 旧版复查

**已在原版 Host 源码上复现一条足以造成持续误取消的卸载失败路径。原帖的 Windows Desktop 环境仍待复现。** 当前环境为 macOS arm64，未找到可用的 Windows 测试主机。复查使用独立临时目录里的 `dsh-v0.2.1-rc.2`（`687f282e8625c6b8d11ff58211a90524be2e4317`）及锁定依赖。原帖引用的 `d1b9c04067` 与该标签在 Auto review、权限预设、Cordis、工具流水线和 Desktop 相关目录的内容一致。旧版 Windows 标准预设启用 `pwsh`、禁用自带 `bash`。该标签的树里找不到 `ops_bash` 注册，也没有原帖使用的 Desktop profile 或工具插件配置，测试里只能用同名的本地替身隔离验证注册生命周期。[原帖与后续样本](https://github.com/deepseek-ai/deepseek-harness/discussions/10041) · [旧版标准预设](https://github.com/deepseek-ai/deepseek-harness/blob/687f282e8625c6b8d11ff58211a90524be2e4317/packages/bundle/web-app/presets/standard.patch.yml#L21)

### 旧版实测

| 条件 | 结果 |
| --- | --- |
| 旧版自带的取消与卸载测试 | 11 例通过。其中一例在迁移第一个会话时，对尚未迁移的第二个 Auto 会话发起调用。此时 gate 已关，第二个会话仍是 Auto，调用在分派前被取消，审核模型收到 0 个请求。正常卸载完成后，两会话迁到 Full access，Auto 目录项撤下。[旧版测试](https://github.com/deepseek-ai/deepseek-harness/blob/687f282e8625c6b8d11ff58211a90524be2e4317/packages/experimental/auto-review/tests/auto-review.spec.ts#L1306) |
| 只移除独立插件注册的 `ops_bash` / `pwsh` 测试替身 | 两个工具从注册表消失，权限仍为 Auto。之后的工具收到一次审核，获准后执行一次。这个对照只验证工具注册的移除。 |
| 实际停用 `sessionProjections` 提供方 | 卸载日志记录 `permission: permissions session projection is not registered`。停用后通过先前保留的权限服务读取，会报 `Cannot read properties of undefined (reading 'stateOf')`。此对照确认直接停用服务会中断权限读取，实测错误与原帖的 inactive-context 异常不同。 |
| 让 Auto 卸载的第一条权限读取访问一个已真正销毁的 Cordis 投影消费者上下文 | 复现 `cannot get required service "sessionProjections" in inactive context`。测试仅把这一次读取路由到已失效的上下文，其余读取走活跃权限服务。卸载返回后会话仍为 Auto，Auto 目录项仍存在。随后两个调用的 caller signal 均未取消，审核请求数为 0，两个调用均返回 `ABORTED_BEFORE_DISPATCH`，工具未执行。同一会话切回 Workspace Write 后下一次调用成功。 |

旧版自带测试在标签检出中可用 `pnpm exec vitest run packages/experimental/auto-review/tests/auto-review.spec.ts -t 'cancellation and integration teardown'` 运行。后三组是临时测试，使用旧版的实际 Cordis、权限服务、Auto review 和工具流水线，未执行 Windows PowerShell 或远程命令。

### 失效与误取消怎样相连

1. **投影读取为何报错。** 旧版 `PermissionPresetService.current()` 动态访问 `this.ctx.sessionProjections.stateOf(...)`。Cordis 在当前注入 Fiber 已没有该服务的注入记录时，会抛出原帖的 inactive-context 异常。该异常可以由旧消费者上下文的失效触发，投影服务在别的活跃上下文中仍可用。后来 `08e48f34b5` 改为保存已注册的投影句柄，读权限时不再经过这层动态查询。[旧版权限读取](https://github.com/deepseek-ai/deepseek-harness/blob/687f282e8625c6b8d11ff58211a90524be2e4317/packages/interaction/permission-presets/src/index.ts#L328) · [Cordis 属性解析](https://github.com/deepseek-ai/deepseek-harness/blob/687f282e8625c6b8d11ff58211a90524be2e4317/vendor/cordis/src/reflect.ts#L152) · [句柄迁移](https://github.com/deepseek-ai/deepseek-harness/commit/08e48f34b583f19453305f78dbc0a554c2099890)
2. **一次读取失败为何会影响新调用。** Auto 卸载先设 `accepting = false`，再遍历会话迁出 Auto。迁移读取抛错时，`finally` 仍会取消审核生命周期。旧 Cordis 逆序清理 effect，用仅在上一步成功时才运行的 Promise 链执行剩余 disposer，迁移失败会跳过注销 Auto 目录项和移除审核监听器。后续调用能从活跃服务读到会话仍为 Auto，又遇到已经关闭的旧监听器，因此在启动审核前取消。受控测试验证了这一因果链。[Auto 卸载与监听器](https://github.com/deepseek-ai/deepseek-harness/blob/687f282e8625c6b8d11ff58211a90524be2e4317/packages/experimental/auto-review/src/index.ts#L675) · [Cordis 清理顺序](https://github.com/deepseek-ai/deepseek-harness/blob/687f282e8625c6b8d11ff58211a90524be2e4317/vendor/cordis/src/fiber.ts#L426)
3. **原帖仍缺哪段证据。** 原帖第二次的第一条 shell 取消早于工具移除事件，`write` 的投影报错随后才出现，此后同轮又有调用成功。另一个 Windows 样本报告 47 次取消，其中 46 次超过 100 毫秒，并观察到同一步里后续调用仍能进入审核代码。旧版工具流水线也会在调用者信号约束和 Auto 生命周期取消等不同分支返回同一错误码。这些记录无法判定原帖两次事故都走了上面的卸载路径。只切换 `/permission auto` 的源码路径负责写权限预设，原帖里的第一次切换与插件 teardown 之间仍缺日志证据。[原帖和两个后续分析](https://github.com/deepseek-ai/deepseek-harness/discussions/10041) · [旧版分派前取消分支](https://github.com/deepseek-ai/deepseek-harness/blob/687f282e8625c6b8d11ff58211a90524be2e4317/packages/core/tools/src/index.ts#L1504)

Windows 原配置的判别证据应包含同一调用 ID 的调用者信号、审核开始与结束、Auto 生命周期信号、插件或投影 Fiber 卸载开始与结束，以及迁移时第一条异常。需要原帖的 Desktop profile、工具提供方和 Host 卸载日志才能锁定第一处失效及其触发动作。
