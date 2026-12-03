# 问题 5：插件能改写工具名和参数，执行与日志不一致

[Issue #5](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/5) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**通俗地说。** 你签了一张写着「转账给张三」的单子，银行存档的也是「转账给张三」。但单子在柜台之间传递时，有人把收款人改成了李四，银行就照着改过的单子转给了李四。存档里永远是张三，钱却到了李四那里。这里改单子的是插件，相当于银行的内部员工，所以这不是外人能利用的漏洞，而是文档承诺的规矩代码没有真正执行。

**现象。** 一个 `tools/execute` 包装插件把 `exec.name` 从 `echo` 改成 `other`。日志里记的是 `echo`，实际执行的是 `other`，`tools/result` 观察者看到的也是 `other`。改写 `exec.arguments` 同理：日志是 `hi`，执行的是 `evil`。在 `tools/pre-execute` 里改名同样生效。

**原因。** 执行对象是普通 JS 对象，TypeScript 的 `readonly` 在运行时不起作用。参数内容被冻结了，但 `arguments` 和 `name` 这两个属性本身可以整体替换。[pipeline.ts#L158](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L158) 真正执行时又按 `exec.name` 重新查找工具。[pipeline.ts#L277](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L277)

**违反的文档。** 「参数不能改写，因为历史、审计、UI 和执行必须一致」（[tools.md#L572](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L572)）；「包装层只能改 `exec.signal`，调用身份不可变」（[tools.md#L782](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L782)）。

**为什么严重度低。** 需要已加载的进程内插件，而插件本来就是被信任的代码，这不是一个安全边界。问题在于文档承诺的不变量在运行时不成立。

**修复与异常处理。** 分支末尾的 Issue 5 提交在执行对象创建时锁定除 `signal` 外的每一个自有字段，包括 `parent`、`schema`、`rootCallId`、`token` 和两个回调，并封闭对象。参数内容继续使用原有的分离快照与深冻结。未提供的可选字段保持缺席，包装器也无法补上它们。用例的输出等价只涉及执行和审计，对象属性反射可以区分两个版本。执行包装器仍可临时更换 `signal`，并在委托完成后恢复。严格模式的直接赋值抛出 `TypeError`，符合工具文档对只读身份和包装器异常的约定。前置阶段或包装器未捕获异常时，工具体没有进入；后置阶段抛出时，工具体已经运行。两者均保留原 `tool/call`，在同一调用的 `tool/result` 写入错误；`tools/result` 观察者看到原身份。插件用 `Reflect.set` 获得 `false` 后继续委托时，原工具仍可成功。[Issue 5 修复提交](https://github.com/Catenaris-Labs/deepseek-harness-fork/commit/254a15cc185759b71402aa765baff64036f6de95)

**证据。** 单元 4 对前置策略、守卫、包装器和后置策略各选四种动作，共 256 组。原版有 170 组违反判据，修复版为 0。两版证书分别比较实际进入的工具及参数、日志、观察者、返回文本、错误状态和错误代码。触发条件只计实际到达的替换动作，修复版的 `patchedToolIdentityRegression` 将其余输入对到原版语义。单元 4 的第二组证书在每个基线上各跑 192 组。每次选一个字段，从四个扩展点任选写入阶段，记录同值写入是否成功，包括可写的信号对照。`fieldTraceFrame` 对任意长度、可混合字段的同值写入序列成立；实测域固定每组一个字段。遗漏后置替换、遗漏父 token 的两个错误触发条件都被内核拒绝。单元 37 的 12 个 Chrome 用例中，七个在审批后分别尝试改写 `callId`、`agent`、`toolSet`、`parent`、`schema`、`rootCallId`、`token`，再核对原审批、执行及结算。覆盖的是字段引用，未对 agent 或工具集内部状态作深冻结。[证书](../../evidence/shared/certificates/ToolIdentity.lean) · [Chrome 回归](../../evidence/gate/unit37-hook-identity/hook-identity.e2e.ts)

**PTC 分派顺序。** 对已注册的普通工具，`createExecution` 在包装器之前执行根调用拒绝检查。四个 PTC 回归均核对普通根调用得到 `UNKNOWN_TOOL`、获准的 `run_code` 才进入包装器、指定字段的同值写入被拒绝，以及两次声明与结果各自的调用 ID。此处只测分派与日志，包装器为获准调用返回固定结果。

单独重跑可在 proof 根目录执行 `../semantic-modeling-harness/bin/smh check evidence/gate/unit4-args/smh.json` 和 `sh evidence/gate/unit37-hook-identity/run.sh`。

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 4 [`a1_original_fails`](../../evidence/shared/certificates/ToolIdentity.lean#L117)、[`a2_original_fails`](../../evidence/shared/certificates/ToolIdentity.lean#L121)、[`a4_original_fails`](../../evidence/shared/certificates/ToolIdentity.lean#L123)、[`fields_original_fails`](../../evidence/shared/certificates/ToolIdentity.lean#L133)。
