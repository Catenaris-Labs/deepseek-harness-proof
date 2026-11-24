# 单元 6 · 沙箱不可用时拒绝执行

在 DeepSeek Harness `2e39e70` 上，**18 个沙箱故障用例和 3 个正对照全部通过**。所有故障用例都没有直接启动原始 Bash 命令，也没有创建命令标记文件。

## 检查方法与结果

测试从真实的 `ctx.tools.execute()` 调用 `bash`，覆盖不使用 job 的前台、使用 job 的前台和后台三条路径。每条路径分别测试 `read-only` 与 `workspace-write`。本地 subprocess 服务记录收到的真实启动参数并照常执行；runner 和原命令各有独立的临时标记。后台用例观察到 job 进入终态之后才检查标记。

| 注入的故障 | 观测到的启动行为 | 前台 / 后台报告 |
|---|---|---|
| 准备阶段返回沙箱不可用 | 没有 subprocess 启动请求 | 前台返回 `SANDBOX_UNAVAILABLE`，后台 job 标记为失败 |
| 沙箱 runner 文件缺失 | 只尝试启动缺失的 runner | 前台返回 `SANDBOX_UNAVAILABLE`，后台终态详情记录 runner 故障 |
| runner 启动后拒绝配置 | runner 启动并留下自己的标记，命令本体没有标记 | 前台返回 `SANDBOX_UNAVAILABLE`，后台终态详情记录 runner 故障 |

三个正对照分别通过三条路径在显式 `danger-full-access` 模式下执行相同命令，均成功写入标记。[集成测试](../../../evidence/isolation/unit6-sandbox-failure/fail-closed.test.ts)

上游 Bash 沙箱、前台超时和 Bash 工具的三组现有测试也跑过，162 个用例全部通过。

## Lean 定理与实现对照

模型把一次调用拆成等待准备、等待 runner、等待命令和终态。子进程启动请求与命令实际运行是两个独立观测。模型里的公开定理涵盖：

- 对任意受限调用的事件序列，任何前缀都不会出现原始 Bash 的启动请求。新增受限 runner 启动必须有一个成功的沙箱准备事件。
- 受限调用要观察到命令执行效果，runner 必须已启动。三种沙箱故障都以「不可用」结算，且没有命令执行效果。
- 进入终态后，任意后续事件都无法改变该调用的状态。显式全权限且命令成功完成的正对照会直接启动原命令，且不询问沙箱提供方。

这 21 个集成用例直接调用由[同一份 Lean 模型](../../../lean/properties/isolation/unit6-sandbox-failure/Unit6/Proofs.lean)编译出的语义程序。每例比较是否询问沙箱、启动请求的类型与顺序、runner 标记、命令标记和不可用结果。只有真实 subprocess 收到的完整 argv 与沙箱提供方返回的 argv 一致，才归为受限启动。

## 边界

本轮验证的是本机 Bash 工具在故障时的执行行为。准备故障来自测试提供方，缺失和拒绝故障经过真实本地沙箱提供方的自定义 runner 配置及真实 subprocess 服务。权限模式由部署配置提供。Lean 定理覆盖模型中的任意事件序列，真实实现的比对限于上述故障和正对照。平台原生沙箱的隔离效果、会话级模式切换、SSH、PowerShell 和 PTC 不在本轮覆盖内。

## 复现

按根目录 README 准备上游检出、依赖和 Lean 4.36.0，在仓库根目录运行：

```sh
(
  (cd lean/properties/isolation/unit6-sandbox-failure && lake build) &&
  TSX_TSCONFIG_PATH=upstream/tsconfig.json node --import ./upstream/node_modules/tsx/dist/loader.mjs \
    --test evidence/isolation/unit6-sandbox-failure/fail-closed.test.ts
)
```
