# 单元 47 · 本机受控文件服务的交付

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是 Host 的 workspace-files 服务挂载生产 `SshFileSystem` 时，Web 从交付卡下载文件。[历史报告](../../docs/history/delivery/unit47-helper-delivery.md)

- **H1 读取的是 helper 一侧的文件。** SSH 文件提供方读写的是 helper 文件系统中的文件，与远端 Bash 和其他工具看到的相同，而不是 Host 本机同路径的文件。[SSH 文件提供方](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ssh/fs-ssh/README.md#summary)
- **H2 失去传输时读取失败。** 读取保留共享的文件系统错误码；传输丢失时报告 I/O 失败，不回退到 Host 本机文件，也不返回部分内容。[使用说明](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ssh/fs-ssh/README.md#use-this-package)
- **H3 下载失败不产生文件。** 读取失败时，Web 显示保存失败，不产生下载。[工作区文件读取](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/workspace-files/README.md#binary-reads)

组件比较让生产 `SshFileSystem` 通过本机管道连接真实 helper，覆盖 H1、H2。H3 和 SSH 回环由真实 Chrome 用例观察，与模型预测比较，并由独立 judge 判定 H1–H3。
