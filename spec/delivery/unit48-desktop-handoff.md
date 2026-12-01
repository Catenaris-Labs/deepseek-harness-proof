# 单元 48 · 交付文件的桌面打开

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`。范围是 Web 在交付卡上选择“在桌面打开”，Host 把文件交给本机打开程序。[历史报告](../../docs/history/delivery/unit48-desktop-handoff.md)

- **O1 只交接本次交付的文件。** 打开请求按交付记录中的序号选择文件；序号指向的文件交给本机打开程序一次，内容与交付时一致。[交付打开](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-deliverables/README.md)
- **O2 越界请求不交接。** 序号不在交付记录范围内时，请求失败，不打开任何文件。[交付打开](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/ui-deliverables/README.md)
- **O3 打开的是交付的那个文件。** 本机接收方收到的路径和内容与交付记录一致。

组件比较对生产 `present.open` 路由覆盖 O1、O2。O3 和真实 Launch Services 接收方由 macOS 用例观察，与模型预测比较，并由独立 judge 判定 O1–O3。
