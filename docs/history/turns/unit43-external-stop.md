# 单元 43 · 停止一个不响应取消的外部工具

将实际 Node 子进程接入生产 AgentLoop 和 Native 工具执行器。子进程先向临时文件写入 before，待测试放行后再写 after 并正常退出。插件收到 AbortSignal，但它调用的外部操作没有取消接口。两例分别在子进程等待时取消轮次、以及允许其正常完成。[测试](../../../evidence/turns/unit43-external-stop/external-stop.spec.ts) · [外部写入程序](../../../evidence/turns/unit43-external-stop/writer.mjs)

两例在放行前均没有工具结果或轮次终态。停止用例确认信号已到达运行中的工具，子进程随后仍完成第二次写入。Host 等外部工作结束，给原调用记一条 ABORTED 结果，以 aborted 结束轮次，没有再次请求模型。正常对照记下一条成功结果，并继续模型步骤直至 completed。两例都核对结果的来源序号及实际文件内容。

该结果区分了工具结果的归属和外部副作用能否撤销。4 条 Lean 定理构建成功，两条实际轨迹均获接受，6 次反向观测被拒绝。本用例的外部子进程最终会退出。对于永远不退出的进程，这组观测未给出 Host 的结束时限。[模型](../../../lean/properties/turns/unit43-external-stop/Unit43/Proofs.lean)

运行 `./unit43-external-stop/run.sh --reporter verbose`。
