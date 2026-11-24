# 单元 22 · Web 文件交付

以 `2e39e70` 为基线、已应用单元 21 的冷恢复补丁。12 条 Lean 定理编译通过，两个真实 Chrome 端到端用例由 Lean 判定器接受。测试使用 Web 标准预设的生产 `write` 与 `present` 工具、真实持久化、真实浏览器文件操作及两个独立工作区。本地 SSE 服务固定模型输出。[规格](../../../spec/delivery/unit22-file-delivery.md) · [Lean 模型](../../../lean/properties/delivery/unit22-file-delivery/Unit22/Proofs.lean) · [浏览器用例](../../../evidence/delivery/unit22-file-delivery/file-delivery.e2e.ts)

| 检查项 | 实测结果 |
|---|---|
| 会话和轮次归属 | A 的前两轮分别显示 `report.txt` 和 `second.txt`，B 的第一轮只显示自己的 `report.txt`。独立读取物理日志核对会话、轮次和原 `present` 调用 ID。 |
| 打开与下载 | 文件发布后修改 A 的 `report.txt`，侧栏预览和 Chrome 下载都得到当前内容。B 的同名文件下载到 B 的不同字节，两个真实下载文件的名称和内容均已核对。 |
| 文件不存在 | 对从未创建的文件调用 `present`，工具行显示失败，日志给出 `FS_NOT_FOUND`，该轮没有交付卡。删除先前已交付的 `second.txt` 后，原卡仍可见，打开端点返回 404，预览显示文件缺失，下载菜单禁用。 |
| 呈现工具未安装 | 独立 Host 的预设不挂载 `present`，模型工具定义中也没有它。受控模型仍发起调用时，Web 工具行显示失败，日志给出 `UNKNOWN_TOOL`，没有交付声明或文件卡。 |
| Host 冷启动 | 真正 `SIGKILL` 原 Host 并以相同数据目录起新进程。三条持久交付声明、归属和卡片恢复。现存文件仍可下载，已删除文件仍明确报缺失。历史事件原样保留，重新打开会话时最多追加普通的 `session/end-seed` 标记，没有触发模型请求。 |
| 文件变更摘要 | 原 Host 的变更清单实际列出 A 新写的 `report.txt`。重启后日志仍保存 `workspace/changes` 公告，其摘要接口返回 404，页面不再显示历史变更卡。 |

Lean 证明成功呈现保留归属和调用 ID，失败和工具缺席不会生成声明，卡片只读取原会话与轮次，同名路径从各自会话读取当前来源。冷启动保留持久声明和变更公告，清空 Host 内存中的变更摘要。两条浏览器测试把真实日志、页面和文件观察交给 Lean 判定器。

用例覆盖标准 Web 预设、普通文本文件和本地工作区。这里的打开操作是浏览器侧栏预览，下载由 Chrome 保存并核对实际字节。未测试外部桌面应用交接、远程文件系统或大文件。

先按根目录说明构建上游产物。可在干净检出上应用单元 21 的[补丁](../../../evidence/recovery/unit21-host-crash-recovery/fix-claimed-prompt.diff)复现本次环境。

```sh
(cd upstream && pnpm run build:artifacts)
./unit22-file-delivery/run.sh --reporter verbose
```

macOS 默认优先使用已安装的 Chrome，其他环境使用 Playwright Chromium。可以通过 `DSH_FILE_DELIVERY_CHROMIUM` 指定浏览器。测试自动清理临时目录、测试宿主和暂存用例。
