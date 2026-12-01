# LemmaScript 能接到哪些 DSH 旧定理

仓库登记了 83 项性质，共引用 175 个不同的 Lean 声明。全部声明可以和 LemmaScript 使用同一版本的 Lean 编译。43 个声明另有针对 DSH 源码投影的迁移证明，其中 39 个来自正向定理栏，4 个来自反例栏。还有 132 个声明缺少这一步。[逐项查看定理、适用范围和缺口](COVERAGE.md)。

## 哪一段是证明

以冷启动后的审批为例，DSH 的 `openTurnClosers` 在打开的 turn 中用一个 Set 跟踪待定审批。读取 `approval/asked` 时加入 ID，读取 `approval/decided` 时删除 ID。修复版重新打开日志时，会为仍在 Set 中的每个 ID 追加取消决定。提取器从两版实际函数读取分支和事件类型，再把「给定 ID 是否在 Set 中」写成 LemmaScript 能编译的 TypeScript。Lean 对任意长度的该 turn 审批日志做归纳，证明如果某个 ID 出现过请求且尚无决定，旧版投影给出空决定、修复版恰好给出一个取消决定。第二次打开时，末尾已经有 `turn/end`，另一个定理直接证明完整日志不会再增长。这里已解码的持久日志是输入，磁盘是否完整保存这段日志单独处理。[提取器](extract-closers.cjs) · [证明](CloserBridge.lean)

| 实现范围 | 已接入的观察与额外适配 |
|---|---|
| 工具关卡和可见性 | 源码的准备、审批和守卫分支连到工具体入口。回调结果和取消时点作为输入。将 JS Map 按工具名投影，证明实际 chain 策略在两个作用域内的遮蔽、限制和快照匹配。[关卡](GateBridge.lean) · [可见性](VisibilityBridge.lean) |
| 工具名和参数 | 在临时副本应用仓库已有的独立补丁，从补丁版读取两个属性的可写性，并定位 JSON 参数冻结。Lean 对旧规格包含的普通赋值操作检查执行、日志和观察者的一致性。依赖 JS 属性和冻结语义、同一个调用头及夹具的正常执行条件。这 4 条只计入补丁版。[补丁与提取器](extract-identity.cjs) · [证明](IdentityBridge.lean) |
| 冷启动、请求与移动 | 对收件箱扫描实现有序 Map、数组 splice 和事件折叠。单请求桥将队列、在途认领和确认入历史分别对应到原模型。另抽取了旧版和修复版生成关闭行的判断，以及普通本地用户的重试收据判断。跨队列移动以一条完整或缺失的持久记录为前提。[收件箱](../lemmascript-inbox/full/PromptBridge.lean) · [关闭日志](CloserBridge.lean) · [移动](MoveBridge.lean) |
| 后台作业 | 将恢复函数的 Map 投影为有序作业 ID。证明任意登记与结算历史经过冷启动后，只有未结算项收到补记，第二次打开不再重复结算。以指定 owner 和冷进程中无保留任务为前提。[证明](JobBridge.lean) |
| 媒体版本、下载和重连 | 提取两版 GET 的版本比较，响应观察为重定向或实际字节。对本地提供方提取 stat 检查和逐块字节计数，证明任意分块在正常读完后返回正确字节。哈希、Buffer、文件流和安全整数属于环境。重连覆盖丢失标记及裁剪后的绝对结束位置；实际单个过大块还可保留 UTF-8 后缀。[版本与重连](ObservationBridge.lean) · [下载](DownloadBridge.lean) |
| PTC 预算 | 从工作线程回调中抽取进入前的双重限额、计数增加和 finally 扣减。用每次调用的新身份把真实的两个计数器对应到模型里的在途调用列表。[证明](ReservationBridge.lean) |

每条迁移都针对表中写明的观察范围。仓库手写了源码提取器和一部分 JS 运行语义，Lean 核查生成定义上的定理。源码形状检查及运行对照提高对提取器的信心；提取过程本身尚无通用 TypeScript 语义保持证明。

## 直接翻译原文件的实测

对 31 个候选生产模块分别取原版和修复版，保留包目录结构，直接运行原生 `lsc gen --backend=lean` 并编译生成文件。原版 20 个模块在生成阶段报错、10 个生成文件、1 个当时还不存在。修复版 21 个报错、10 个生成文件。两个版本都只有 1 个模块通过后续 Lean 编译，该模块生成了 0 个 method。以上仅统计选定模块的整文件入口。单独提取函数，或者给不受支持的语法编写适配器，结果可以不同。[模块、首个诊断及每项性质对应的候选文件](native-survey.json) · [复查脚本](survey.py)

有几类缺口需要不同的证据。工具结果模型按来源序号识别已结算调用，实际恢复器还检查 callId、turn、step 及事件种类。现在已对普通批处理结果证明两种判断一致：每条结算行引用产生它的开始序号，两个身份在已登记的开始记录中各自唯一。允许不同 step 复用公开 ID。完整日志解码器对所有生产者维持这些条件仍需独立证明。[结算证明](SettlementBridge.lean)进程 I/O 定理则谈 TCP 缓冲区、EOF 和 inode，单独翻译 TypeScript 无法产生内核语义。另有一些定理的前提本身就是规格。`Unit4.ran_as_logged` 的参数含 `Spec i o`，因此本实验先在补丁版的明确输入域内证明 `Spec`，再调用原定理。[Unit4 源码桥](IdentityBridge.lean) · [全部边界](COVERAGE.md)

## 复现

工具链和依赖安装见[收件箱实验](../lemmascript-inbox/README.md)。从仓库根目录运行，`LSC_ROOT` 指向已构建的 LemmaScript 0.6.16 检出目录，`lean` 和 `lake` 在 PATH 中。

```sh
./experiments/lemmascript-inbox/check.sh --catalog
python3 experiments/lemmascript-catalog/coverage.py --require-all
```

第一条命令重新提取、生成并编译所有适配模块，编译全部登记的旧定理，再检查每个迁移证明的公理、对原定理的引用以及结论中通往生成定义的依赖。准许的 Lean 标准公理为 `propext`、`Classical.choice`、`Quot.sound`。收件箱对照执行 2,235 条历史，作业恢复 22,143 组，工具准备阶段 1,200 组，turn 关闭 3,110 组，输出环游标 164 组，本地文件读取 90 组，工具调用结算历史 64 组。文件读取使用注入的字节流和 stat 值。第二条是单独的全覆盖门槛，有任何缺项就返回非零。

```sh
python3 experiments/lemmascript-catalog/survey.py > /tmp/dsh-native-survey.json
python3 experiments/lemmascript-catalog/coverage.py
```

原版 DSH 为 `2e39e704`，修复基线为 `f8448f25`。旧模型固定在 Lean 4.36.0，LemmaScript 固定在 4.34.0。统一构建时只在临时副本调整 Unit9 中两处 tactic，使相同的定理陈述能在 4.34.0 通过。[兼容差异](lean-4.34-unit9.patch) · [目录编译器](audit.py)
