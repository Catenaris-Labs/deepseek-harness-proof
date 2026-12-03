# 单元 7 · 会话额外写权限隔离

被测版本为 DeepSeek Harness `2e39e70496aa02986ca6a820c5d497e816b69d7e`。这是[第二版跟踪 issue](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)的第三项。

- **S1 会话隔离。** 额外写权限属于指定的活跃 Session 对象。其他活跃会话、无会话调用，以及用同一 ID 和日志重建的 Session 都不会继承该注册。部署配置提供的共享目录权限独立生效。
- **S2 撤销与独立注册。** 调用注册的 disposer，或卸载拥有该注册的插件，都会撤销该次注册对后续调用的授权。相同会话对同一目录的另一条活跃注册应继续生效。撤销一个会话的权限不改变另一个会话的独立注册。
- **S3 逐调用快照。** 已解析的文件策略保留当时的工作区和额外目录集合。后来新增或撤销授权都不改变这份已解析的值。新调用根据当前配置重新解析。
- **S4 文件效果。** 在 `workspace-write` 下，针对测试域中的已存在物理目录，写入仅可发生在该调用的工作区或其授权的额外目录。被拒绝的写入返回 `FS_SANDBOX_DENIED`，保持目标文件原样。

出处：[逐调用策略与注册生命周期](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/sandbox.md#ctxsandboxpolicy--sandboxpolicyservice)和[文件系统沙箱](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/fs/fs-sandbox/README.md#how-the-fence-behaves)。实验目录位于自动可写的临时目录之外；模型的根目录标签表示彼此分离的物理目录。模型只给单个额外目录发放动态授权，部署共享目录始终存在。快照实验显式将先前取得的策略交给文件后端；真实工具调用始终现场解析。整个实验不需要 shell、网络或实际的会话持久化。
