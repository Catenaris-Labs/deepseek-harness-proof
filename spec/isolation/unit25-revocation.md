# 单元 25 · 会话授权撤销与文件版本

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。范围是 LiveShare 查看者的授权撤销，以及 owner 访问带版本号的会话文件链接。[历史报告](../../docs/history/isolation/unit25-revocation.md) · [问题 #7](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/7)

- **V1 版本号约束内容。** 带版本号的会话文件地址只在文件当前内容与该版本一致时返回内容；版本不一致（过期、任意或缺失）时，重定向到当前版本，返回的字节与最终地址的版本一致。[会话媒体引用](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/README.md#session-media-references)
- **V2 撤销立即生效。** 撤销查看者的授权后，新请求被拒，尚未发出的附件答复被取消，现有订阅结束；owner 的访问不受影响。[LiveShare 查看者](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/liveshare/README.md)
- **V3 撤销不改变任务。** 撤销查看者不会停止或重跑 owner 的后台任务。[后台任务](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/docs/subsystems/jobs.md#session-lifecycle-records)

组件比较对生产会话媒体路由覆盖 V1。原版的版本号由文件元数据（设备、inode、大小、修改时间）组成，不由内容决定，组件比较的 24 个输入全部违反 V1；Chrome 用例另在元数据检查与读取之间替换文件，复现返回新字节的情况（问题 #7）。修复版以内容摘要为版本号，全部满足。V2、V3 由真实 Web Host 用例检查；其中任务用例的观察与模型预测比较，并由独立 judge 判定 V2、V3。
