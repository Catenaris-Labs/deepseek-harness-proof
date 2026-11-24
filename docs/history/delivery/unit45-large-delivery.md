# 单元 45 · 大文件交付的整文件读取边界

在真实 Web Host 上把 workspace-files 的 `maxFileBytes` 配为 4 MiB，两条 Chrome 用例从会话交付卡的右键菜单发起下载。先将一条已完成的交付记录写入测试会话，再在对应工作区放置随机二进制内容。[Chrome 用例](../../../evidence/delivery/unit45-large-delivery/large-delivery.e2e.ts)

| 源文件大小 | 浏览器结果 | 交付记录 |
| --- | --- | --- |
| 4,194,304 字节 | 下载一次，文件名正确，下载文件与原文件逐字节相同 | 保留 |
| 4,194,305 字节 | 界面显示保存失败，未产生下载事件 | 保留 |

3 条 Lean 定理描述恰好达到上限时交付完整内容、超限时拒绝以及成功交付的内容一致性。真实用例在 TypeScript 中完整比较字节，将长度和 SHA-256 摘要带入 Lean 判定。两条轨迹被接受，6 次反向观测被拒绝。[Lean 模型](../../../lean/properties/delivery/unit45-large-delivery/Unit45/Proofs.lean)

运行 `./unit45-large-delivery/run.sh --reporter verbose`。覆盖本地文件、配置后的整文件读取上限和浏览器下载。断点续传、默认 32 MiB 上限的性能、远程文件系统及外部桌面应用接手属于不同范围。
