# 单元 32 · 重启后继续会话与恢复工具卡片

在带有单元 21、23、25、30、31 本地补丁的 `2e39e70` 上，两条真实 Web Host 冷恢复回归均通过。每例先让轮次结束并刷盘，对测试启动的 Host 发送 `SIGKILL` 并等待退出，再用相同的会话目录启动另一个 PID。新 Host 通过正式 `session/events` 接口读回原会话，Chrome 用新的浏览器上下文打开它。两次进程之间保留同一个本地 HTTP 模型服务，以便记录是否有意外的模型请求。[测试](../../../evidence/recovery/unit32-call-restart/call-restart.e2e.ts) · [Host 启动与退出检查](../../../evidence/shared/web-host.ts)

| 场景 | 新 Host 首次打开原会话 | 随后操作和结果 |
| --- | --- | --- |
| 同批两次声明 `u32-reused` | 冷读得到原来的失败尝试、两个重复 ID 和 `INVALID_RESPONSE` 终态。界面显示失败，工具体执行次数为零。 | 从 Chrome 在原 sessionId 下发送新 requestId，让第二轮合法使用同一调用 ID。新 Host 只执行一次 `ARG_FRESH`，模型收到 `RESULT_FRESH`，轮次完成。 |
| 同一轮分两步使用 `u32-reused` | 新 Chrome 上下文恢复两张卡。第一张保留 `ARG_ALPHA`、成功状态和 `RESULT_ALPHA`，第二张保留 `ARG_BETA`、失败状态和 `RESULT_BETA`。 | 整页刷新后仍逐卡相符。工具体记录中只有旧 PID 的两次执行。新 Host 没有发出模型请求或重跑工具。 |

**观测方法。** 每次工具体进入都会在独立文件中记录 PID、调用 ID 和参数。两个场景都比较了旧 Host 退出前的物理日志和新 Host 冷读的完整事件序列。续跑后再次通过正式接口和磁盘交叉核对，确认旧事件仍是原样前缀，用户消息各自保留原 requestId。发给本地模型服务的后续请求包含原用户消息，被拒绝的工具声明与结果均未进入模型历史。测试用本机受控服务提供 DeepSeek Messages 流，进入工具体、日志落盘、重新加载以及卡片渲染均走实际代码。[工具体探针](../../../evidence/recovery/unit32-call-restart/probe.mjs)

**Lean。** 5 条定理通过编译。模型按终态记录逐轮恢复会话，复用单元 31 的源事件归属和按步骤分卡规则。定理证明重复批次的失败终态保留已有卡片并开放下一轮，完整回放等于先恢复再追加，且下一轮可以合法复用刚被拒绝的 ID。两条来源匹配的结果来自不同步骤时，恢复后各自保留对应调用的结果。浏览器另行逐卡核对展开的参数文本。两条真实轨迹均通过 Lean 判定，删除冷读历史或新轮、丢卡或对调卡片等 6 份反向观测均被拒绝。[Lean 模型和定理](../../../lean/properties/recovery/unit32-call-restart/Unit32/Proofs.lean)

以下命令用于已构建且含上述补丁的上游检出。

```sh
./unit32-call-restart/run.sh --reporter verbose
```

适用范围为轮次已有终态且持久化完成后的重启，使用标准 Web 配置、JSONL 后端和本地测试工具。未覆盖工具执行中途崩溃、尚未刷盘的数据或修复前已经损坏的历史。
