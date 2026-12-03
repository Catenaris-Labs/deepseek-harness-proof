# 问题 7：文件被替换时，旧版本链接返回新内容

[Issue #7](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/7) · [验证总结](../../summary.md) · [性质追溯表](../../docs/PROPERTIES.md)

**通俗地说。** 图书馆的书带版本号。你借「第 1 版」，管理员先查目录确认是第 1 版，转身去书架拿书时，书已经被换成了第 2 版，他就把第 2 版给了你，封皮上还贴着「第 1 版」。不过书一旦换了版，借第 1 版本来就会被引导去拿第 2 版，所以你最终拿到的内容没有区别，只是标签贴错了。

**现象。** 文件链接带版本号 `v`，响应头是「一年内不变」（`immutable`）。如果在 Host 检查完版本号、读取文件之前，文件被替换，旧版本链接会返回新文件的内容，浏览器还会把这个结果当作旧版本永久缓存。

**原因。** 先 `stat` 拿版本号，再单独 `readBytes` 读内容，两步之间没有保证是同一份文件。[media-references.ts#L35](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/media-references.ts#L35) · [#L52](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70/packages/api/session-controller/src/media-references.ts#L52)

**为什么危害很小。** 文件一旦被替换，旧版本链接本来就会被 302 重定向到新版本（版本号对不上）。所以无论有没有这个竞争，打开旧链接最终看到的都是新内容。区别只在于「旧版本号」这个缓存条目里装的是新内容。除非有功能依赖「版本号等于内容身份」，否则用户感受不到。

**修复。** 先读出字节，用字节的 SHA-256 作为版本号，只有请求的版本与它相符才返回 200，否则 302 到新版本。[fix-media-content-version.diff](../../evidence/isolation/unit25-revocation/fix-media-content-version.diff) 代价是 HEAD 请求也要读文件。Chrome 1/1，媒体路由测试 24/24。

**复核意见：机制确认，但实际影响很小。建议降级，不必单独上报。**

**规则定理。** 模型照原版建，修复版是它的 `fixed` 变体。被违反的规则在原版模型上证明为否定（或证明反例运行的结果），反例即上面在真实代码上复现的运行；同一规则在 `fixed` 变体上证明成立：单元 24 [`s3_route_original_fails`](../../lean/properties/isolation/unit24-web-identity/Unit24/Spec.lean#L51)；单元 25 [`v1_original_fails`](../../lean/properties/isolation/unit25-revocation/Unit25/Spec.lean#L34)。
