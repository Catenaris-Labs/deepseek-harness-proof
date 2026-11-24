# 单元 7 · 会话额外写权限隔离

在 DeepSeek Harness `2e39e70` 上，**24 组策略回放全部与 Lean 模型一致**，共检查 **2,440 次真实文件写入尝试**。授权只作用于对应的会话；撤销影响新调用，已解析的旧策略保留原有权限。

## 规格与证明

[Lean 模型](../../../lean/properties/isolation/unit7-session-isolation/Unit7/Proofs.lean)将每次授权表示为指定会话的一条独立注册，将逐调用策略保存为权限值。八条定理覆盖：

- 改变一个会话的授权不会影响另一个会话的策略。任意多个其他会话的变更也不影响该策略。
- 同 ID 的重建会话和无会话调用均无该运行时授权。部署级共享目录保持可写。
- 撤销最后一条授权会拒绝未来的写入。撤销其中一条时，其他仍活跃的同目录授权继续生效。
- 任意后续授权变更保留已解析策略；拒绝的写入保留目标原内容。[规则和出处](../../../spec/isolation/unit7-session-isolation.md)

## TypeScript 和实际文件效果

[Probe](../../../evidence/isolation/unit7-session-isolation/probe.ts)使用真实的 `SandboxPolicyService`、`write` 工具和 `SandboxedFileSystem`。每个检查点都让会话 A、会话 B、刚用受测会话的相同 ID 和日志重建的 Session、以及无会话调用，分别尝试写两个会话工作区、部署回退目录、共享目录和额外目录。独立读取磁盘上的文件来验证写入结果。所有实验目录都在自动可写的临时根目录之外。

| 维度 | 覆盖 |
|---|---|
| 注册序列 | 单条授权；同一会话对同一目录有两条独立授权；两个会话各持有同一目录的授权 |
| 撤销方式 | 调用该条授权的 disposer，或卸载拥有该条授权的 Cordis 插件 |
| 磁盘初始状态 | 目标不存在，或目标含有原始内容 |
| 旧策略 | 授权前解析的策略在授权期间和撤销后均无法写入额外目录；授权期间解析的策略在撤销后仍可写入 |
| 结果 | 2,080 次走普通工具入口的写入，加 360 次使用保留策略直接调用真实文件后端的写入，均符合模型；上游相关 56 个测试全部通过 |

证明覆盖模型中的授权变更序列。实现检查限于 `workspace-write`、固定且物理分离的目录，以及上表的有限操作序列。旧策略实验验证的是同一策略对象的后续行为；真实持久进程、工作区移动、路径竞态及 shell 和网络沙箱尚未纳入。

## 复现

按根目录 README 准备固定版本的依赖和 Lean 4.36.0，从仓库根目录运行：

```sh
(
  cd evidence/isolation/unit7-session-isolation &&
  (cd lean && lake build) &&
  ../../../semantic-modeling-harness/bin/smh check smh.json --report report.json
)
../semantic-modeling-harness/bin/smh trace check evidence/isolation/unit7-session-isolation/trace.json --root upstream
```

初次检查使用 smh `ebb170b`。如果仓库本身位于系统临时目录，可以通过 `DSH_UNIT7_FIXTURE_PARENT` 指定一个在默认临时写权限之外、已有且可写的目录。probe 会检查测试目录的位置，并在每个用例结束后清理。
