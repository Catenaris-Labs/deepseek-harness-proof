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

## 复查

使用本仓库的 DSH 子模块和已构建的 LemmaScript 提交 `a3eee9168434d7dec79447e00fcb70d2682d4c0a`，Lean 4.34.0。将 lean 和 lake 加入 PATH，PI_ROOT 指向 Pi 提交 `cf9b1ba2afff889d676cfe76a87357bf5478f171` 的源码根目录。

```sh
export LSC_ROOT=/absolute/path/to/built/LemmaScript
export PI_ROOT=/absolute/path/to/pi
./experiments/security-catalog/check.sh
PI_AGENT_LOOP="$PI_ROOT/packages/agent/src/agent-loop.ts" ./experiments/permission-entry/check.sh
```

[文件清单](sources.json)按完整文件 SHA-256 固定两个实现。[提取器](extract.cjs)检查相应的 TypeScript AST，投影条件、返回字段和调用位置，再交给 LemmaScript 生成 Lean 定义。[形式证明](Proofs.lean)直接引用这些定义。脚本编译生成的纯函数、方法及定理，并逐条打印公理依赖。[运行对照](compare.cjs)在内存中执行所列原函数或方法，用合成的注册表、父链、密钥和权限状态对照投影；其通过数单独报告。

循环与外部服务需要额外适配。网关的同步删除和后续查表建模为单个事件的在册状态；单次回调间的并发按 JS 事件循环的先后顺序量化。远端条件回调抽象为缺席、返回或抛错。会话索引读建模为纯查表，保留祖先链的次序。字符串预览的切片和重复按码点列表解释。源码摘要、AST 检查和运行对照只支撑这些对应关系；把 TypeScript 运行的全部行为精化到 Lean 仍是独立的证明义务。网络、文件持久化与操作系统权限也位于这一步之外。
