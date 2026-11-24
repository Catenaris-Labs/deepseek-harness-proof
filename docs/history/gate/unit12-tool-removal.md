# 单元 12 · 工具移除后的会话投影与取消

在上游 `2e39e70`（`0.2.2-rc.5`）的真实 Web 组合中，**只移除工具未复现 #10041 的后续误取消**。测试从活跃 Auto 会话的 `standard` preset 卸载实际的 Bash 和文件搜索插件，并观察到 `developer/message` 记录 `bash`、`glob`、`grep` 被移除。两种卸载时机下，仍可用的 `write` 和 `read` 共 **6/6** 次成功，同一轮继续并正常结束。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

| 场景 | 实际结果 |
|---|---|
| 第一条 Bash 结束后移除工具 | 已完成的 Bash 写入保留。后续两个 `write` 和一个 `read` 均接受 Auto 审核并执行，同一轮以 `completed` 结束。 |
| Bash 审核挂起时移除工具 | Bash 的审核信号仍有效。允许响应返回后，已卸载的 Bash 得到 `UNKNOWN_TOOL`，没有写文件。后续两个 `write` 和一个 `read` 均成功。 |
| 工具移除后，主动停用 Host 的 `session-projection` 条目 | 已执行的调用保留效果。挂起的 `write` 收到来自 Auto review 卸载的取消信号，晚到的允许响应结算为 `ABORTED_BEFORE_DISPATCH`，没有写文件。持久化日志记录 `turn/end: aborted / disposed`，同一轮未发起下一条 `read`。 |

第三组是服务故障对照。旧权限插件上下文在卸载完成后直接读取服务时，确实抛出了 `cannot get required service "sessionProjections" in inactive context`。当前的权限读取仍通过已保留的投影句柄读到了卸载迁移后的 `danger-full-access`，旧 Auto 目录项已撤回。正常工具结果里没有出现该投影异常。上游历史实现使用动态服务查询，后来迁移到了保留句柄。 [迁移提交](https://github.com/deepseek-ai/deepseek-harness/commit/08e48f34b583f19453305f78dbc0a554c2099890)

原帖第二次事故里的 shell 调用取消发生在工具移除日志之前，随后 `write` 报投影异常，后续同轮调用恢复。这个先后关系只说明几件事相邻发生。当前实验直接停用投影服务时，AgentLoop 销毁会结束整轮。验证范围是 macOS Web/Chrome、单会话和脚本化模型响应。原帖 Windows Desktop、具体的 `ops_bash` / `pwsh` 配置及其投影异常的触发原因仍待确认。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

## Lean 与复现

[Lean 模型](../../../lean/properties/gate/unit12-tool-removal/Unit12/Proofs.lean)的五条定理覆盖工具移除保留其余审核环境、已移除工具拒绝派发、尚可用工具继续执行、投影停用后的轮次终止，以及晚到审核结果不能执行。三组浏览器结果均通过 Lean 判定器。负对照验证判定器会拒绝后续调用被误取消、已移除工具继续执行、投影停用后晚到允许仍触发写入，以及旧 getter 异常进入工具结果。 [规格](../../../spec/gate/unit12-tool-removal.md)

按根目录 README 准备依赖和 Lean，构建上游产物后从仓库根目录运行：

```sh
(cd upstream && pnpm run build:artifacts)
sh evidence/gate/unit12-tool-removal/run.sh --reporter verbose
```

默认使用 macOS 上已安装的 Chrome 或 Playwright Chromium。可通过 `DSH_TOOL_REMOVAL_CHROMIUM` 指定浏览器。测试只改变临时 Host 的 Loader 状态，并清理临时配置和工作区。
