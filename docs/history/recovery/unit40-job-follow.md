# 单元 40 · 后台输出断线续读

两个用例在同一个真实 Web Host 上分别建立三代 `job/follow` WebSocket 连接。第一代收到 `头\n` 后断开，实际续读游标为 UTF-8 字节位置 4。断开期间生产者依次写入三块各 6 字节的中文输出。第二代从 4 续读，随后在线收到最后一个字节 `Z` 和终态。第三代从末尾 23 连入，只收到开启帧和终态。[WebSocket 用例](../../../evidence/recovery/unit40-job-follow/job-follow.e2e.ts)

| 活动缓冲区 | 第二代最早可读字节 | 续读输出 | 缺失提示 |
| --- | --- | --- | --- |
| 64 字节 | 0 | 甲甲、乙乙、丙丙、Z | 无 |
| 12 字节 | 10 | 乙乙、丙丙、Z | 第一条输出帧带 `lossy: true`，精确缺失区间为 [4, 10) |

每一帧的下一游标都等于最后一个块的 UTF-8 末尾位置。测试逐块核对 stdout/stderr、字节位置、文本以及终态位置。每例四个反向轨迹被拒绝，覆盖缺失标志错误、游标错误、块起点错误以及末尾重复交付。[4 条 Lean 定理及判定器](../../../lean/properties/recovery/unit40-job-follow/Unit40/Proofs.lean)

测试使用仍在同一 Host 内存中的本地 Job。运行 `./unit40-job-follow/run.sh --reporter verbose`。


**浏览器提示。** 另跑两条真实 Chrome 回归。任务面板已显示「头」后断开承载连接，让后台任务继续输出，再由客户端自行连接。两例均从字节 4 续读。64 字节缓冲时，界面保留原文本并补齐三段输出，没有缺失提示。12 字节缓冲时，界面保留原文本，补上仍可读的「乙乙」「丙丙」，并实际显示 *… earlier output dropped …*。第 5 条定理证明缺失谓词与游标落在最早可读位置之前等价。Chrome 两例的四次反向检查均被拒绝。[浏览器回归](../../../evidence/recovery/unit40-job-follow/job-gap-screen.e2e.ts)

运行 `./unit40-job-follow/run-screen.sh --reporter verbose` 复跑界面用例。
