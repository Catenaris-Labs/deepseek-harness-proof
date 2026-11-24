# 单元 48 · macOS 桌面应用接手交付

真实 Chrome 打开会话交付卡，测试通过该浏览器的认证上下文调用生产 `present.open` 接口。macOS Launch Services 返回已注册的临时 AppKit 文档接收器，Host 经过生产路径核对后使用系统 open 启动它。接收器独立记录收到的路径、进程 ID 和文件内容。测试为随机专用扩展名注册接收器，结束时注销并清理。[浏览器及 Host 回归](../../../evidence/delivery/unit48-desktop-handoff/desktop-handoff.e2e.ts) · [AppKit 接收器](../../../evidence/delivery/unit48-desktop-handoff/Receiver.m)

同一交付事件只有第 0 项。请求第 1 项返回 404，尚无接收回执；请求第 0 项返回 204。独立应用随后读到原路径和全部 16,385 个字节，与源文件逐字节相同。HTTP 接受响应和应用确实读到文件分别取证。3 条 Lean 定理和 3 次反向判定通过。[Lean 规格](../../../lean/properties/delivery/unit48-desktop-handoff/Unit48/Proofs.lean)

在有桌面会话和 Xcode 命令行工具的 macOS 上运行 `./unit48-desktop-handoff/run.sh --reporter verbose`。接收器放在项目下的临时测试目录，系统临时目录中的接收器在本机的应用发现接口里未出现。该测试覆盖特定注册应用的 Host 交接，应用选择请求由测试发出，未操作系统默认应用或用户现有文档。
