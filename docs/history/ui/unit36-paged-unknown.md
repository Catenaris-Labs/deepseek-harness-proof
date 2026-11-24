# 单元 36 · 已执行工具的未知结果如何分页恢复

在 `2e39e70` 加单元 35 及之前补丁的基线上，三条真实 Chrome 回归通过两条。失败发生在单独补回第二步声明时：卡片一直显示「结果未知」，但工具名和参数为空。应用本单元补丁后，同样的三条严格回归全部通过。下表记录修复后的观测。[Chrome 测试](../../../evidence/ui/unit36-paged-unknown/paged-unknown.e2e.ts) · [修复补丁](../../../evidence/ui/unit36-paged-unknown/fix-unknown-card-head.diff)

| Chrome 收到的历史 | 第一张卡 | 第二张卡 |
| --- | --- | --- |
| 从结果首屏一次补齐历史 | `unit36_first_probe / ARG_ALPHA / RESULT_ALPHA` | `unit32_probe / ARG_FRESH`，结果未知 |
| 分开加载，先补入第二步声明和启动记录 | 第一步的页仍被扣住 | 立即显示 `unit32_probe / ARG_FRESH`，结果未知 |
| 独立对照，单独补入第二步声明 | 第一步的页仍被扣住 | 立即显示 `unit32_probe / ARG_FRESH`，结果未知 |
| 再加载第一步历史 | 保留第一步原结果 | 三例均保留第二步自己的名称、参数和未知状态 |
| 恢复原始传输并刷新 | 保留第一步原结果 | 三例均显示 `unit32_probe / ARG_FRESH`，结果未知 |

**崩溃点。** 同一会话、同一轮的两步都使用 `u33-reused`。夹具等待第二步工具体写入独立效果文件并返回 `RESULT_FRESH`，在结果写入会话前暂停。此时 JSONL 已写入两个启动事件和第一步结果。测试强杀旧 Host，再用新进程打开同一份日志。恢复补出的 `TOOL_OUTCOME_UNKNOWN` 指向第二步启动事件的序号，轮次以 `interrupted` 结束。重试原请求、刷新浏览器以及再重启一次后，效果文件仍只有旧进程写入的 `ARG_ALPHA` 和 `ARG_FRESH`，模型请求也没有增加。[崩溃屏障](../../../evidence/recovery/unit33-interrupted-step/barrier.mjs) · [执行与重启检查](../../../evidence/shared/step-crash.ts)

**页面边界。** 实测第二步声明、启动、未知结果依次为序号 20、21、22。真实 Host 的单消息首包包含这三项。与单元 35 一样，前两例先向 Chrome 交付从结果开始的连续后缀，补页采用 Host 原始响应。分开加载时，第二步的真实补页同时带回声明和启动。测试等待 Chrome 以声明序号请求更早历史，再扣住响应读取 DOM，确保第一步尚不可见。

独立对照在首包里用同一份日志的一条 `request/header` 占据启动记录的序号，不提供该工具的名字或参数。这样事件序号仍连续，Host 应 Chrome 请求返回的上一页恰好只有第二步声明。原始磁盘日志、恢复结果及其来源序号都保留。「只靠声明」是受控观测，默认分页在本例中会带回启动记录。[分页夹具](../../../evidence/shared/paged-cards.ts)

**修复。** Web 原先仅为 `TOOL_NOT_STARTED` 从声明恢复字段。现在遇到 `TOOL_OUTCOME_UNKNOWN` 且窗口中缺少启动记录时，卡片也从同一步、同一 callId、序号早于该结果的最终声明读取工具名和原始参数。组件回归对两种错误码均核对原错误和空启动时间。真实 Chrome 的三种分页轨迹中，效果文件都只有旧 Host 的两条记录，两次重启的执行次数均为零。[实现和组件回归](../../../evidence/ui/unit36-paged-unknown/fix-unknown-card-head.diff)

**Lean。** 4 条定理通过编译，分别证明已结算的第一步加上待结算的第二个启动只需补一个未知结果、单独的同一步声明足以在规格里恢复卡片字段、加载第一步历史后两张卡仍保持各自归属、恢复计划不会派发工具。判定器还检查 DOM、来源序号、轮次终态、刷新与外部效果。5 种反向检查均被拒绝，包括重跑、刷新后颠倒两卡、未知结果引用第一步启动、第二张借用第一步参数、把未知写成未启动。修复前后使用同一份 Lean 源码和判定器，保留了中间页、完整历史和刷新后的逐卡断言。[模型与定理](../../../lean/properties/ui/unit36-paged-unknown/Unit36/Proofs.lean)

在已应用单元 35 及之前补丁的检出旁运行。需要 Lean、仓库锁定的 Web 依赖以及 Chrome。

```sh
git -C upstream apply fix-unknown-card-head.diff
(cd upstream && pnpm run build)
./unit36-paged-unknown/run.sh --reporter verbose
```
