# 单元 22 · 文件交付规格

一次成功的 `present` 调用为原会话、原轮次和原调用 ID 写入 `deliverables/presented`。文件卡读取该声明。同名路径可以属于不同会话，界面和文件操作都应按原会话解析来源。同一会话里后续轮次的交付应出现在各自的轮次下。

预览和下载读取来源路径上的当前内容。文件发布后被修改时，用户应拿到修改后的字节。文件发布后被移除时，历史交付声明依然可见，访问应明确报文件缺失。工具找不到文件或呈现工具未安装时，工具调用应显示失败，也不应产生交付声明或文件卡。

冷启动可重新读取持久化的 `deliverables/presented`，恢复原会话和轮次的卡片。来源文件仍可访问时，卡片仍能下载它。`workspace/changes` 的公告只记录轮次，当前 Host 保存的文件变更清单和差异属于活跃会话。重启后可读取旧公告，早前的变更清单不会因此复原，页面不应显示一张无法打开的旧变更卡。

[Lean 模型](../../lean/properties/delivery/unit22-file-delivery/Unit22/Proofs.lean)定义声明、按归属选卡、按会话读取当前文件、重启后的持久和内存状态。[真实 Web 测试](../../evidence/delivery/unit22-file-delivery/file-delivery.e2e.ts)通过已构建的 Host 和浏览器观察这些边界。

## 编号规则

- **D1 交付归属原会话。** 一次成功的 `present` 为原会话、原轮次和原调用 ID 写入 `deliverables/presented`；同名路径按各自会话的工作区解析。[交付卡与工作区文件](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/workspace-files/README.md#use-this-package)
- **D2 读取当前内容。** 预览和下载读取来源路径上的当前内容；文件被移除时明确报告缺失。[工作区文件读取](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/workspace-files/README.md#binary-reads)
- **D3 失败的交付不留卡片。** 工具找不到文件或呈现工具未安装时，调用显示失败，不产生交付声明或文件卡。
- **D4 冷启动恢复交付卡。** 重启后读取持久化的 `deliverables/presented`，恢复原会话和轮次的卡片；变更清单不随公告复原。

组件比较在两个独立工作区上直接读取，覆盖 D1、D2。D3、D4 由真实 Web 用例观察，与模型预测比较，并由独立 judge 判定。
