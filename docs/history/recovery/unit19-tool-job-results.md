# 单元 19 · 并行工具与后台任务的结果归属

上游 `2e39e70`（`0.2.2-rc.5`）的 14 条 Lean 定理和 4 个真实 Chrome 端到端用例通过。Native 和 Node PTC 各跑一例乱序工具批次和一例多 Job 验证。[规格](../../../spec/recovery/unit19-tool-job-results.md) · [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1)

## 并行读取

三个实际 `read` 调用已同时进入各自的分派包装层后，按 C、B、A 放行。B 读取缺失的文件，A 和 C 返回各自唯一的文件内容。C 与 B 完成时，持久化提交仍在等待队首 A。全部完成后，Native 的持久化结果及下一次模型请求都按 A、B、C 排列。Node PTC 的子调用审计也按 A、B、C 落盘，`Promise.allSettled` 中的成功值和拒绝原因分别来自对应子调用，下一次模型请求收到的是 `run_code` 的汇总结果。[浏览器用例](../../../evidence/recovery/unit19-tool-job-results/tool-job-results.e2e.ts)

## 后台任务

每种执行器都从模型真正发起后台任务。以下四项都先显示 `running`，并用原 Job ID 读取第一段输出。随后以 B、F、A、C 的顺序结算。

| Job | 创建方式 | 终态及输出 |
|---|---|---|
| A | 真实 Bash | `completed`，退出码 0，只收到 A 的最终标记。 |
| B | 真实 Bash | `completed`，退出码 7，Web 显示警告，模型保留退出码，只收到 B 的最终标记。 |
| C | 真实 Bash，经 Web 确认停止 | `killed`，原因为 `cancelled by the user`，保留已经产生的 C 输出，后续无新输出。 |
| F | 通过真实 `ctx.jobs.start` 注册的受控生产者 | `failed`，Web 和模型都收到生产者失败详情以及 F 的最终输出。 |

启动响应中的 ID、持久化注册和结算记录、`job_output` 输入、浏览器 `job/follow` 的打开与终态帧使用同一 ID。PTC Job 的审计同时指向实际创建 Job 的子调用和外层 `run_code`。先在浏览器阅读输出后，模型仍能首次读到每项的启动输出，结算后只读到各自的新输出，再读无重复；Web 保留每个任务累积的输出。在两个 Job 用例中，完成通知配置为只送达状态，输出留给显式 `job_output` 读取。

## Lean 与复现

Lean 证明结果提交是输入顺序的前缀，已提交结果取自本调用的槽位，两个不同 ID 的完成更新可交换。Job 定理涵盖按 ID 更新状态和输出、终态不再修改、Web 观察不推进模型游标，以及模型只读取新增输出。真实用例把采集结果交给 Lean 判定器。判定器还拒绝了八种人工篡改，包括交换结果、提前提交、串 Job ID、串输出、将非零退出误报为 `failed`、重复读出同一输出、丢失失败详情和错误的 PTC 归属。[Lean 模型](../../../lean/properties/recovery/unit19-tool-job-results/Unit19/Proofs.lean)

范围限于单个活跃 Host、同一会话、可并行的只读工具和有保留输出的进程内 Job。缓冲区淘汰、多会话所有权以及 Host 重启后的恢复需要独立验证。测试用模型脚本控制发出的调用，读文件、Native 调度、Node PTC、Bash、Job 注册表、Web 和持久化都使用上游实现。

按根目录说明准备上游检出、依赖和 Lean 后运行。

```sh
(cd upstream && pnpm run build:artifacts)
./unit19-tool-job-results/run.sh --reporter verbose
```

macOS 默认使用已安装的 Chrome，其他环境默认使用 Playwright Chromium。可通过 `DSH_TOOL_JOB_RESULTS_CHROMIUM` 指定浏览器。运行后清理临时工作区和暂存用例。
