# 单元 24 · Web 身份与文件授权边界

**受限查看者能读共享会话，无法替 Host owner 完成审批，也无法读取其交付文件的原始内容。** 测试使用上游 `2e39e70496aa02986ca6a820c5d497e816b69d7e`（`0.2.2-rc.5`）的本地构建，保留单元 21 和 23 的冷恢复补丁。[规格](../../../spec/isolation/unit24-web-identity.md)

| Chrome 用例 | 实测结果 |
| --- | --- |
| 共享会话里有 owner 待批审批 | 查看者能读会话历史，活动事件流收到普通会话状态事件。审批请求没有送达该流。同一待批事件的答复从查看者的独立浏览器上下文发出，Gateway 返回 `gateway/invocation-unavailable`。owner 答复抵达前，审批审计没有决定，Bash 没有写入文件。owner 答复成功后，日志只有一条对应的 `allowed-once`，文件只写入一次。 |
| owner 通过 `present` 交付文件 | 持久化日志记录了真实交付路径。owner 在 Chrome 交付卡片菜单下载到原始字节，通过媒体路由也能读到同一内容。查看者能读该会话历史，三个文件 RPC `stat`、`read`、`readBytes` 均返回 `remote-access/denied`。带版本参数和不带版本参数的两个媒体 URL，GET 和 HEAD 均返回 HTTP 403。 |

9 条 [Lean 定理](../../../lean/properties/isolation/unit24-web-identity/Unit24/Proofs.lean)覆盖查看者答复不改变状态或副作用、交互和 Peer/事件绑定、合法批准只生效一次、读取共享时间线与读取原文件的权限分离，以及文件响应不泄露原始内容。两条 Chrome 用例的观测均通过 smh Lean 判定器。Gateway 事件权限、LiveShare 查看者策略、媒体路由和二进制文件 RPC 的 76 个上游定向测试通过。

## 部署范围

owner 通过产品的启动令牌登录。查看者以独立测试 Cookie 进入真实 Host 的认证服务，绑定生产 `share-viewer` principal 和 LiveShare 权限策略。模型响应及 Relay 提供的身份与分享授权由夹具提供。Web 页面、HTTP、WebSocket、Gateway、审批、Bash、文件访问及持久化都走实际实现。默认单 Host Web 的启动令牌登录共享同一个 owner Peer。

外部 Relay/SSO 登录与撤销、两个独立 owner 账户、会话授权撤销与路径变化的并发、已打开的文件流、浏览器账户切换后的缓存，以及已经启动的持久进程仍待验证。

## 复现

先按根目录说明准备 Lean、上游依赖和构建产物。用本机的 Chrome 或 Playwright Chromium 运行。

```sh
./unit24-web-identity/run.sh --reporter verbose
```

`DSH_UNIT24_UPSTREAM` 指定另一份已构建检出。`DSH_UNIT24_CHROMIUM` 指定浏览器可执行文件。[测试代码](../../../evidence/isolation/unit24-web-identity/web-identity.e2e.ts)
