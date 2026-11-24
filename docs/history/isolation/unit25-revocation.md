# 单元 25 · 会话授权撤销与文件版本

基线为 `2e39e70`，本地构建含单元 21 和 23 的冷恢复补丁。修复前 10 条 Lean 定理通过。原版真实 Web Host 和 Chrome 的四个用例中，三个符合规格，一个观察到版本号与文件内容不一致。[形式规格和判定器](../../../lean/properties/isolation/unit25-revocation/Unit25/Proofs.lean) · [Chrome 测试](../../../evidence/isolation/unit25-revocation/revocation.e2e.ts)

| 用例 | 规格与观测 |
| --- | --- |
| 查看者读取会话附件 | 已获得字节、尚未发往查看者的附件答复在撤销时取消。新请求被拒，owner 仍可读取原附件。 |
| owner 从交付卡片下载 | 文件读取完成后替换路径，当前下载保存原字节，再次下载保存替换后的字节。 |
| owner 访问带版本号的文件链接 | 元数据检查后、文件读取前替换同一路径，旧 URL 返回 HTTP 200 和新字节。Lean 判定该结果违反版本一致性。 |
| owner 的 Bash 后台任务 | 撤销使查看者的现有订阅结束，新订阅被拒。原任务在同一 ID 下完成并产生一次文件效果。 |

测试使用本地凭据与授权夹具和生产 LiveShare 查看者读取服务。模型把 Host 待发送的响应和已经传出的内容分开。覆盖的下载暂停点位于应用层，网络分片、浏览器缓存复用和外部 Relay/SSO 的撤销传播不在本轮观测内。

```sh
./unit25-revocation/run.sh --reporter verbose
DSH_UNIT25_EXPECT_VERSION_RACE=1 ./unit25-revocation/run.sh --reporter verbose
```

应用媒体补丁、重建上游 Host 后，第一条命令按严格规格检查。第二条用于未应用补丁的原版构建，要求版本用例实际观察到旧链接返回新字节，且 Lean 判定器给出拒绝。

## 修复后

[媒体补丁](../../../evidence/isolation/unit25-revocation/fix-media-content-version.diff)用同一份字节快照计算内容版本并返回正文。新旧摘要不同时，旧链接请求返回无正文、不可缓存的 302。Chrome 随后在新 URL 收到新字节。HEAD 同样读取受大小上限约束的内容，以取得准确版本和长度。

新增的两条 Lean 定理证明成功 GET 的版本与响应体摘要相等，以及遇到摘要不同的替换内容时必须重定向。修复后共 12 条定理通过，单元 25 四条严格 Web 回归、单元 24 两条 Web 回归和媒体路由 24 个定向用例全部通过。

从已构建且尚未应用本补丁的检出复核修复：

```sh
git -C upstream apply fix-media-content-version.diff
(cd upstream && pnpm run build:artifacts)
./unit25-revocation/run.sh --reporter verbose
```

共享组件驱动从仓库根目录运行，使用上游的 TypeScript 路径映射解析 `@deepseek-ai/dsh-fs-local`。它同时读取单元 22、25、48 的 Lean 可执行文件，输出中的 `--version 24 inputs matched` 对应本单元的 HTTP 路由差分。

```sh
(cd lean/properties/delivery/unit22-file-delivery && lake build)
(cd lean/properties/isolation/unit25-revocation && lake build)
(cd lean/properties/delivery/unit48-desktop-handoff && lake build)
TSX_TSCONFIG_PATH=upstream/tsconfig.json node --import ./upstream/node_modules/tsx/dist/loader.mjs evidence/shared/compare-delivery.mjs
```
