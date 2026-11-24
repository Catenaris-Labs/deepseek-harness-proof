# 单元 24 · Web 身份与文件授权边界

## 规格

1. Host owner 和 LiveShare 查看者的权限由已认证的 Peer 主体决定。默认 Web 启动令牌的浏览器 Cookie 统一映射至同一个 owner Peer。共享会话读取权来自查看者的分享授权。
2. 审批答复需要可交互的 owner Peer，并绑定到该 Peer 持有的活动事件流和事件 ID。查看者发出同一个待批事件的答复时，应收到拒绝，原审批仍待批，工具没有副作用。owner 的对应答复可以正常完成一次调用。
3. 查看者可以读取授权会话的时间线。该授权不包含 Workspace 文件的元数据、文本或二进制读取，也不包含 Host 的精确匹配媒体路由。即使文件已经作为交付记录出现在共享会话，原文件仍由 owner 下载。媒体路由的 GET、HEAD 和带版本参数的地址都受相同的主体限制。

[默认 Web 凭据与 Peer](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/host/authentication-token/src/index.ts) · [Gateway 审批答复](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/gateway/src/index.ts#L474) · [LiveShare 查看者 Peer](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/liveshare/src/host/viewer-lifecycle.ts#L284) · [文件授权分类](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/experimental/liveshare/src/endpoint-classification.ts#L157) · [精确匹配路由的身份检查](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/client/connection/src/rpc-host.ts#L157)

## 模型与实测

[Lean 模型](../../lean/properties/isolation/unit24-web-identity/Unit24/Proofs.lean)区分认证主体、交互能力、Peer 和事件 ID。审批模型把本用例的单次批准及对应副作用计数合并成一个状态转换。文件模型区分共享时间线访问与原文件访问，并分别表示拒绝、元数据和内容。定理适用于该模型。真实 Chrome 用例检查部署观测是否满足同一规格。
