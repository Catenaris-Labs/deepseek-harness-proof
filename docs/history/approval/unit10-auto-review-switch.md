# 单元 10 · 同一轮切换 Auto review

在上游 `2e39e70`（`0.2.2-rc.5`）的真实 Web 组合中，**人工审批挂起时切到 Auto review，随后合法调用被连续取消的现象未复现**。两种审核时序里的后续调用都通过审核并执行，共 **14/14** 次。原帖记录的是 Windows Desktop `0.2.1-rc.2` 上同一轮的七次 `ABORTED_BEFORE_DISPATCH`。 [讨论 #10041](https://github.com/deepseek-ai/deepseek-harness/discussions/10041)

## 浏览器验证

每轮从 Workspace Write 开始。第一条 Bash 申请 `danger-full-access`，审批卡出现后暂不答复。在切换场景，测试用认证的 Web API 执行 `/permission auto`，与权限菜单走同一 Host 命令。随后在浏览器点击原卡的 **Allow once**。此时记录的顺序为 `approval/asked` → `permission/preset: auto` → 同一审批 ID 的 `approval/decided: allowed-once` → 第一条 Bash 的成功结果。

| 场景 | 真实结果 |
|---|---|
| 保持 Workspace Write | 原审批通过，后续七次全部成功，没有 Auto reviewer 请求。 |
| 同一轮切到 Auto | 原审批通过，后续七次逐个收到 Auto reviewer 的允许结果并执行，页面显示该轮最终回复。 |
| 同一轮切到 Auto，暂挂第一次审核 | 首个后续写入等待审核，期间无文件和工具结果。放行后，后续七次全部执行并显示最终回复。 |
| 同一轮切到 Auto，审核挂起时点 **Stop generating** | 观察到审核请求的取消信号，再释放脚本中的允许响应。挂起的写入返回 `ABORTED_BEFORE_DISPATCH`，目标文件不存在，原先已批准的 Bash 标记文件仍存在，本轮以 `aborted` 结束。 |

成功轮复刻了原帖后续调用的类型顺序：`write`、`write`、Bash、Bash、Bash、`read`、Bash。测试按工具调用 ID 检查每条结果，验证 Bash 与 `write` 的落盘内容，并确认 `read` 返回此前写入的标记。主模型输出和审核响应均由同一个脚本化模型适配器提供。Web 应用、审批界面、命令处理、Auto review 插件及原生工具均来自上游。测试环境为 macOS 27.2 arm64 和 Chrome 157。Windows Desktop、实际模型供应商及原帖另一条插件热重载路径仍待复查。

## Lean 与复现

[Lean 模型](../../../lean/properties/approval/unit10-auto-review-switch/Unit10/Proofs.lean)的七条定理覆盖预设切换保持原待批状态、人工审批的调用隔离、已有审批继续执行、新调用经过审核、获准调用进入执行、派发前检查及已取消调用拒收晚到的允许结果。浏览器将观测结果交给同一个模型的 Lean 判定器。额外检查确认判定器拒绝七次异常取消、跳过审核和批准前写入。 [规格](../../../spec/approval/unit10-auto-review-switch.md)

按根目录 README 准备上游检出、Node 依赖和 Lean 4.36.0，从仓库根目录运行：

```sh
(cd upstream && pnpm run build:artifacts)
sh evidence/approval/unit10-auto-review-switch/run.sh --reporter verbose
```

macOS 有 Chrome 时使用该安装，其余环境默认使用 Playwright Chromium。可通过 `DSH_AUTO_SWITCH_CHROMIUM` 指定可执行文件。脚本将测试暂存到上游 Web 测试目录，退出时清理。
