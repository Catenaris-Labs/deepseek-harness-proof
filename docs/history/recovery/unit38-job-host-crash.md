# 单元 38 · 后台 Job 跨 Host 崩溃

在 `2e39e70` 加既有本地补丁的 Web Host 上，停止发起任务的轮次后，后台 Job 仍能产生输出。强杀 Host 并用同一份数据目录重启后，原 Job ID 可用于关联会话历史，实时注册表中已没有该 Job。四例各进行了两次冷启动，均未重跑生产者。[Host 回归](../../../evidence/recovery/unit38-job-host-crash/job-crash.e2e.ts)

## 规格

本单元采用随 Web Host 运行的 `jobs-local` 契约。已落盘的注册和结算记录应保留原 Job ID、owner、创建调用和时间；只有注册时，历史应保留“缺少结算”这一事实。进程重启后不恢复实时输出缓冲区。曾写入 `job_output` 工具结果或完成通知的字节，仍可通过会话历史读取。[本地注册表契约](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/jobs/jobs-local/README.md) · [会话生命周期记录](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/jobs.md#session-lifecycle-records)

## 真实 Host 的四个用例

脚本模型发起一个受控进程内生产者，再调用生产 `job_output` 读取首段 `U38_SAVED`。测试等到模型确实收到这段输出，保持下一次模型响应未结束，随后通过 `session/cancel` 停止轮次。收到 `turn/end` 时生产者仍处于 `running`，随后才写出尾段 `U38_TAIL`。测试在旧 Host 上通过真实 WebSocket `job/follow` 逐字节核对两段，再刷新会话日志到磁盘并发送 `SIGKILL`。[生产者与停止观察](../../../evidence/recovery/unit38-job-host-crash/producer.mjs) · [进程和磁盘夹具](../../../evidence/shared/web-host.ts)

| 崩溃前状态 | 用原 ID 恢复的历史 | 恢复后的输出 |
| --- | --- | --- |
| 运行中，仅注册已落盘 | 原注册记录；没有结算事件或完成时间 | 首段在工具结果中，尾段只在旧缓冲区出现 |
| 正常完成，短输出 | 原注册和 `completed` 结算，原因是生产者完成 | 首段在工具结果中，尾段在完成通知里 |
| 用户对 Job 调用 `job/kill`，短输出 | 原注册和 `killed` 结算，原因是显式停止 Job | 首段在工具结果中，尾段在完成通知里 |
| 正常完成，尾段额外含 4,096 个 ASCII 字节 | 原注册和 `completed` 结算 | 首段在工具结果中。超出默认内联上限的尾段未写入完成通知，重启后无法用原 ID 续读 |

两次冷启动都逐事件比对旧磁盘日志前缀，随后在会话 API 与实际 JSONL 文件中再次核对生命周期和输出。新 Host 的 `job/list` 返回空列表，`job/follow` 报原 ID 未知，`job/kill` 返回 `job/not-found`。用原 requestId 重试收到 `accepted`，会话保持空闲。独立执行文件每例只有一条旧 Host 的 PID 和 Job ID。正常结算后的通知可在旧 Host 唤醒一轮，测试单独计数；冷启动没有新增模型请求。

## Lean 与边界

8 条定理覆盖已存历史、缺失或已有结算、实时注册表与缓冲区、生产者执行计数、重复恢复，以及只有内存尾段不同的状态在相同历史和执行计数下得到相同的恢复状态。4 条真实轨迹均获 Lean 判定器接受。每例另外拒绝 7 种错误观测：生产者重跑、停轮误杀 Job、旧 ID 重现于实时列表、增删既有结算、把未读尾段错放进已存工具结果、旧输出流仍可恢复、历史换成另一 Job ID。[模型和判定器](../../../lean/properties/recovery/unit38-job-host-crash/Unit38/Proofs.lean)

生产者使用真实注册表和模型侧工具，但其工作在 Host 进程内完成。外部 shell 子进程是否残留、远端或持久化 Job 后端、断电撕裂、未刷盘事件及 Chrome 的展示均未在此单元验证。缺少 `job/settled` 是历史不完整，不能据此给外部工作判定终态。

在已构建的上游检出旁运行 `./unit38-job-host-crash/run.sh --reporter verbose`。需要 Lean、上游依赖和本机回环网络。
