# 单元 21 · 领取后丢失请求的修复

在上游 `2e39e70` 应用[修复补丁](../../../evidence/recovery/unit21-host-crash-recovery/fix-claimed-prompt.diff)后，五个真实 Host 冷恢复用例都符合 Lean 规格。领取窗口的回归用例检查原 `requestId` 和消息 ID 在重启后仍出现在待办队列，并确认模型只处理一次，日志只写入一条对应的 `user/message`。处理完后再次提交同一 ID，仍返回受理，日志和模型请求数均不增加。

修复回放原有 inbox splice 事件。冷恢复把当前未完成步骤中已领取但尚未录入会话的输入放回原队列开头，保留已持久化的消息对象。已写入 `user/message` 的输入从候选中移除，显式取消的队列删除不会成为候选。恢复队列的事件先于步骤和轮次关闭事件写入。如果只写下了部分恢复事件，再次启动会从已有插入事件识别已恢复的原消息 ID，接着补齐剩余事件。复用现有的日志事件和字段。

另外四个用例继续通过。未领取的输入只处理一次。工具副作用前后崩溃时，已记录调用但尚无持久结果仍标为 `TOOL_OUTCOME_UNKNOWN`，真实 Bash 没有重跑。已落盘结果保留原调用归属。五个用例的未完成轮次均进入 `interrupted`，二次重启不会重复生成终态。Session 与 AgentLoop 的 114 个定向测试也通过，包含部分修复写入后的重试、显式取消及 fork 不恢复父会话待办。

在干净的 `2e39e70` 检出上复现。若已应用补丁，可从构建开始。

```sh
git -C upstream apply fix-claimed-prompt.diff
(cd upstream && pnpm run build:artifacts && pnpm run build:check)
./unit21-host-crash-recovery/run.sh --reporter verbose
```

补丁保存在验证仓库，未提交到上游。它恢复日志末尾依然有打开轮次的记录，已由旧版本写下 `turn/end` 的历史丢失记录不会被重新激活。
