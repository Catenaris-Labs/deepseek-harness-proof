# 一次权限拒绝能否阻止工具体执行

对 Pi 和 DSH 各证明一个命题。观察对象是调度器为**这一次调用**进入注册工具的 `execute`。同一批里另一次获准调用可以执行。调用开始事件、审批界面、错误结果均可能在工具体没有执行时出现。

| 系统和版本 | 拒绝的来源 | 从决定到工具体的路径 |
|---|---|---|
| [Pi cf9b1ba](https://github.com/earendil-works/pi/blob/cf9b1ba2afff889d676cfe76a87357bf5478f171/packages/agent/src/agent-loop.ts#L708-L779) | `beforeToolCall` 返回 `block: true` | 准备阶段返回 `immediate`。串行路径跳过执行分支，并行路径在把执行任务加入队列前就结束本次迭代，直接调用路径立即返回。三条路径都无法到达这次调用的 `prepared.tool.execute`。 |
| [DSH f8448f25](../../upstream/packages/core/tools/src/pipeline.ts) | 预执行策略给出 `deny`、询问得到的有效决定为 `deny`，或允许后守卫给出拒绝 | `prepare` 给出 `post-result`，异常路径给出 `final-result`。原生批调度的 `startCall` 只对 `dispatch` 分支调用执行管线。因此不会经由 wrapper 进入本次注册的工具体。[批调度源码](../../upstream/packages/core/tools/src/batch.ts) |

[Lean 定理](PermissionProof.lean) 对任意建模的取消、异常及后续调度条件成立。两条允许路径也由 Lean 检查，以确认模型确实允许工具执行。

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
