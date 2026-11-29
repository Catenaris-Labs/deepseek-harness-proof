# 问题 5：插件能改写工具名和参数，执行与日志不一致

[Issue #5](https://github.com/VeriInfra-Lab/deepseek-harness-fork/issues/5) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**通俗地说。** 你签了一张写着「转账给张三」的单子，银行存档的也是「转账给张三」。但单子在柜台之间传递时，有人把收款人改成了李四，银行就照着改过的单子转给了李四。存档里永远是张三，钱却到了李四那里。这里改单子的是插件，相当于银行的内部员工，所以这不是外人能利用的漏洞，而是文档承诺的规矩代码没有真正执行。

**现象。** 一个 `tools/execute` 包装插件把 `exec.name` 从 `echo` 改成 `other`。日志里记的是 `echo`，实际执行的是 `other`，`tools/result` 观察者看到的也是 `other`。改写 `exec.arguments` 同理：日志是 `hi`，执行的是 `evil`。在 `tools/pre-execute` 里改名同样生效。

**原因。** 执行对象是普通 JS 对象，TypeScript 的 `readonly` 在运行时不起作用。参数内容被冻结了，但 `arguments` 和 `name` 这两个属性本身可以整体替换。[pipeline.ts#L158](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L158) 真正执行时又按 `exec.name` 重新查找工具。[pipeline.ts#L277](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/core/tools/src/pipeline.ts#L277)

**违反的文档。** 「参数不能改写，因为历史、审计、UI 和执行必须一致」（[tools.md#L572](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L572)）；「包装层只能改 `exec.signal`，调用身份不可变」（[tools.md#L782](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/tools.md#L782)）。

**为什么严重度低。** 需要已加载的进程内插件，而插件本来就是被信任的代码，这不是一个安全边界。问题在于文档承诺的不变量在运行时不成立。

**修复。** 创建执行对象时把 `name` 和 `arguments` 设成不可写。[fix-freeze-identity.diff](../../evidence/gate/unit4-args/bugs/fix-freeze-identity.diff) smh 穷举的 256 组输入里，原版有 170 组与规格不符，打补丁后全部消失。只覆盖这两个字段；`callId`、`agent`、`toolSet` 同样可写（见单元 37），但还没证明改它们会造成错误分派。

```sh
cd evidence/gate/unit4-args
echo '{"id":1,"input":{"pre":"keep","guard":"keep","wrapper":"replaceName","post":"keep"}}' \
  | ../upstream/node_modules/.bin/tsx --tsconfig ../upstream/tsconfig.json probe.ts
# 输出里 executedTool 为 other，loggedTool 为 echo
```

**复核意见：确认，本次重新运行过上面的命令。**
