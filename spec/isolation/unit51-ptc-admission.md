# 单元 51 · Node PTC 启动与宿主回调上限

被测版本为 `2e39e70496aa02986ca6a820c5d497e816b69d7e`，修复版为本仓库的 fork。workspace-write 策略下，真实 Seatbelt 和 Node 工作进程运行同一个程序，程序并发或依次调用宿主回调；另有沙箱提供方返回 `SandboxUnavailableError` 的情形。[历史报告](../../docs/history/isolation/unit51-ptc-admission.md)

- **A1 沙箱不可用时不启动。** 沙箱提供方无法生成启动命令时，不启动 Worker，不进入任何回调，运行以 `sandbox-unavailable` 结算。[PTC 运行时](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#use-this-package)
- **A2 Worker 在沙箱内带堆上限启动。** 每次运行只启动一个 Worker，启动命令经 Seatbelt 包装，V8 老生代堆参数原样传到沙箱命令和实际启动的 Node。[配置](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#configuration)
- **A3 未完成回调数有上限。** 同时未完成的回调超过 `maxPendingCalls` 时，超出的调用不进入宿主，运行以 protocol 错误结算并报告超出上限；不超过时全部进入并成功。[配置](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#configuration)
- **A4 未完成回调的参数字节有总预算。** 未完成回调的参数按线路上的 UTF-8 字节计入 `maxMessageBytes`：恰好等于预算的两个并发调用都进入；超出一个字节时第二个不进入并报告超出上限；前一个结束后再发起的调用不受它影响。[配置](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#configuration)
- **A5 计数随回调结束释放。** 两个重叠回调中先结束的一个只释放自己的名额和字节，无论哪个先结束；不属于本批的调用提前完成不改变计数；整批结束后计数归零，新的调用可以进入。[配置](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/ptc-runtime/ptc-runtime-node/README.md#configuration)

组件比较在 vitest 中驱动真实 Node PTC 工作进程和 Seatbelt，读取实际启动命令、回调进入次数、结算和生产调度器的计数。A1–A5 都在这些轨迹中观察。
