# 单元 45 · 大文件交付的整文件读取边界

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是 Web 从会话交付卡下载文件时，workspace-files 对整文件读取的 `maxFileBytes` 上限。[历史报告](../../docs/history/delivery/unit45-large-delivery.md)

- **L1 上限内的文件完整读出。** 以空选项读取的整文件，在 `maxFileBytes` 以内时逐字节完整返回。[二进制读取](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/workspace-files/README.md#binary-reads)
- **L2 超限的文件被拒绝而不是截断。** 超过 `maxFileBytes` 的整文件读取失败，不返回截短的内容。[二进制读取](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/workspace-files/README.md#binary-reads)
- **L3 失败不改变交付记录。** 下载失败时界面报告保存失败，不产生下载，会话中的交付记录保留。[交付卡与下载](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/workspace-files/README.md#use-this-package)

组件比较对每个上限和文件内容直接调用生产 `readBytes`，覆盖 L1、L2。L3 由真实 Chrome 用例观察，与模型预测比较，并由独立 judge 判定 L1–L3。
