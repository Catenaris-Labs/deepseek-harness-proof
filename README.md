# Formal Verification of the DeepSeek Harness Runtime

English | [中文](README.zh-CN.md)

**Website:** [https://catenaris-labs.github.io/deepseek-harness-proof/](https://catenaris-labs.github.io/deepseek-harness-proof/) — what is proved, what was fixed, and how each fix was checked, in English and Chinese.

**Technical report** · Target: [`deepseek-ai/deepseek-harness`](https://github.com/deepseek-ai/deepseek-harness) commit `2e39e70496aa02986ca6a820c5d497e816b69d7e` (2026-11-18)

Version 2 covers runtime authorization and isolation. Each unit states and proves its properties in Lean and checks the implementation with differential or integration tests. [Issue #1](https://github.com/Catenaris-Labs/deepseek-harness-proof/issues/1) tracks the work.

The [model coverage for units 9–52](docs/LEAN-MODEL-COVERAGE.md) maps each specification to Lean theorems, runtime evidence and tested input bounds (in Chinese).

**Current status.** Units 1–8 check the tool-call gate and isolation. Units 9–52 follow requests end to end through approval, queues, crash recovery, file delivery and the Web UI. The 52-unit review and its follow-ups confirmed ten implementation issues. The Host baseline includes ten fixes, one commit per finding. The [summary](summary.md) states what the Lean proofs establish and which specifications the implementation violates, with the evidence and patch status for each. These findings have not been reported upstream. Sections 1–3 below are the version 1 report and cover units 1–4 unless noted otherwise; section 3.2 also lists the ten issues.

## Abstract

DeepSeek Harness is an agent runtime: the model proposes tool calls, and the harness decides whether and how they run. That decision is made at a single *tool-call gate* made up of visibility restrictions, policy, user approval and guards. The gate is the only barrier between the model and real side effects such as file writes, command execution and network access.

We split the gate into four units. For each unit we translated the code into a Lean semantic model and used the differential-testing tool smh to check that the model matches the real TypeScript code, injecting bugs to show that the check itself catches errors. We then wrote rules from the official documentation and proved that the model meets them.

Result: **assuming plugins follow the rules, we found no path that lets a tool run while bypassing the gate.** We found one gap between what the documentation promises and what the runtime enforces: a plugin can rewrite a call's arguments and tool name, so that what runs, what is logged and what was approved disagree. A two-line change fixes it. We also found several documentation inconsistencies that need a decision from the maintainers.

---

## 1. What DeepSeek Harness is

DeepSeek Harness (`dsh`) is an open-source agent runtime from DeepSeek AI, currently in developer preview. It is built on the Cordis plugin framework with an "everything is a plugin" architecture. The model adapter, the tool registry, the session log and even the agent loop itself are plugins, and any of them can be replaced through configuration. There is no privileged core: you extend the harness by mounting a plugin next to the others.

An agent runs in a loop. It sends the session history and the available tools to the model, the model returns a set of tool calls, the harness executes them and writes the results back to the session, and the next round begins. Everything the model sees must be reconstructable from the session log.

### 1.1 The tool-call gate

Between the model proposing a tool call and the tool actually running, the call passes through these layers:

1. **Visibility.** A tool is registered globally or inside a scope (a preset or an agent). A scope can `restrict` the tools it inherits. A restricted tool is absent from the prompt and refuses execution. At the start of each step, AgentLoop takes a snapshot of the visible tools (`resolve`), and every call in that step is checked against the snapshot.
2. **Executor.** In native mode the model calls tools directly. In code mode (PTC) the model can only call `run_code`; the program then issues sub-calls through bindings.
3. **Execution pipeline.** Every call, including each PTC sub-call, goes through these stages in order:
   - `tools/pre-execute` policy: allow, deny, cancel, or ask for approval;
   - user approval: only "allowed once" proceeds;
   - guards: any guard can deny the call, and guards can only deny, never allow;
   - `tools/execute` wrappers, then the tool body;
   - `tools/post-execute`, and finally the `tools/result` notification.
4. **Logging.** Calls and results are written to the session log (`tool/call`, `tool/result`; PTC sub-calls also log `tool/ptc-dispatch-start` and `tool/ptc-dispatch`).

Policy, guards and wrappers are all supplied by plugins. So the gate is only as safe as two things: whether the pipeline behaves as documented, and whether a plugin can overstep what it is allowed to do.

## 2. What we did

### 2.1 The question

The documentation makes many promises about the gate, for example:

- "a denial cannot be overturned";
- "guards can only make restrictions tighter";
- "sub-calls traverse the full pipeline";
- "arguments cannot be rewritten because history, audit, UI, and execution must agree".

Our question: **does the real code keep these promises?**

### 2.2 Method

The project started with hand-written Lean models of the TypeScript implementation and organised the documentation into numbered specifications later. Each model now follows the original `2e39e70`, bugs included, and the fork `254a15c` is its `fixed` variant. The following three parts explain what each kind of evidence establishes.

1. **Specify the behaviour.** Rules cite an upstream manual, README, JSDoc or design note. We keep a rule for each plausible reading. When one is more demanding we mark it. Incompatible readings and undocumented behaviour are listed as places where the documentation is ambiguous. Source traces pin both the rule text and the relevant code.
2. **Check the accuracy of the model.** Give the same inputs to executable Lean and the production TypeScript probe and compare the observed fields. For larger systems, replay real events, certify finite domains and scan persisted prefixes. Mutation testing measures which deliberate changes the model comparison detects. The production models are hand translations. Neither LemmaScript nor Thales produced an executable translation of the production PTC cancellation predicate. [Translation trial](docs/SMH-TRANSLATION.md)
3. **Check the specification.** Every numbered rule is a Lean theorem over the model inputs: proved where the original keeps it; where it does not, disproved on the original model with the counterexample reproduced on the real code, and proved on the `fixed` variant. Independent executable predicates (judges) also check real outputs on the declared domains. A judge can accept several outcomes for the same input. Properties comparing two histories, such as guard monotonicity, still need a theorem or a paired test. The named ambiguity checks compare raw rejected inputs and observed results on both pinned versions. A finite run establishes exactly the cases it covered. [Rules](spec/) · [Mutation results](docs/SMH-MUTATIONS.md)

### 2.3 Scope

| Unit | What is checked | Inputs | Cases |
|---|---|---|---|
| 1 Gate | One call through policy, approval, guards, cancellation and wrappers | whether the tool exists, five policy decisions, four approval answers, 0–3 guards, seven cancellation points, and more | 21,000, exhaustive |
| 2 Visibility | Registration, shadowing, restriction, disposal, step snapshots | operation sequences over the global, preset and agent layers | 89,063 valid sequences, exhaustive; plus 5,000 random long sequences |
| 3 Code mode | Direct calls, sub-calls, mid-program restriction or replacement, cancellation | direct call target, program calls, policy, approval, guards, mid-program event | 7,488, exhaustive |
| 4 Consistency | Whether what runs, what is logged and what observers see are the same call | four actions at each of four extension points | 256, exhaustive |
| Side check | Registry changes between preparation and execution | with or without snapshot, kind of change, when it happens | 32, exhaustive |

The real code under test includes the tool registry, scopes, the native and PTC executors, batch scheduling, the execution pipeline and the approval service. Only external inputs are stubbed: policy listeners, the approval responder, guards and tool bodies return fixed answers chosen by the input. The PTC runtime is a scripted double that calls bindings in order, the same approach upstream's own tests use.

## 3. Results

### 3.1 Main result

**Assuming plugins follow the rules, the gate keeps its documented promises.** In no case did a tool run after a policy denial, an unapproved ask, a guard denial, a restriction, or a cancellation. Specifically:

- Unit 1: denials and cancellations cannot be overturned; guards only tighten and their order does not matter; an ask proceeds only after approval; approved calls still go through guards.
- Unit 2: a scope's own registrations are exempt from restrictions; restrictions intersect and their order does not matter; a step snapshot stops admitting a tool as soon as it is disposed, replaced or newly restricted, and never brings back a disposed registration.
- Unit 3: in PTC mode only `run_code` is directly callable; every sub-call goes through the full pipeline; restricted tools have no binding in the program; a restriction or same-name replacement during a program takes effect immediately.
- Side check: model-initiated calls carry a step snapshot, so any registry change after preparation makes the call fail instead of running a different definition.

These properties are proved on the Lean models (35 theorems across units 1–4; units 1–52 and side-lookup now hold 733 hand-written model theorems and 377 rule theorems, and the shared model another 171), and the scope-chain and dispatch-time models match the real outputs in the checked domains. Unit 4 compares each version with its own execution semantics. Its independent judge distinguishes the original and patched behaviour. The 2026-11-21 run with smh `67df033` detected 22 of 25 injected bugs. On the same 25 injected faults with smh `a1f8d71`, the model detects 22 and the independent judge detects 21. The combined check detects 22. The forward fix and the side probe are reported separately. [Mutation results](docs/SMH-MUTATIONS.md)

### 3.2 Issues found

System tests confirmed ten implementation issues. Each violates a specification on the original implementation. The summary gives the violated property, the counterexample, the triggers and the patch and regression evidence for all ten findings. [Summary](summary.md)

| # | Issue | Unit | Impact |
|---|---|---|---|
| [1](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/1) | Duplicate call IDs in one batch make the session log unreadable | 31 | Session can no longer be opened |
| [2](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/2) | A Host crash loses a claimed prompt that was not yet in history | 21 | User input disappears; retry is deduplicated |
| [3](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/3) | Cold-loaded "not started" tool cards lack tool name and arguments | 34 | UI only |
| [4](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/4) | Reused call IDs merge two tool cards into one | 30, 31 | UI only |
| [5](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/5) | Plugins can rewrite tool name and arguments (Issue 1 below) | 4 | Audit disagrees with execution |
| [6](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/6) | Approvals pending at a crash never get a decision record | 23 | Audit only |
| [7](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/7) | An old version URL can serve replaced file content | 25 | Minor |
| [8](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/8) | A torn JSONL append during steering loses an accepted prompt, including with default zstd | 14 / 21 follow-up | Patched Host promotes it with a single durable move |
| [9](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/9) | A crash while a background job runs leaves its registration without a settlement record | crash-prefix sweep / Unit 38 | Patched writable resume records one interrupted settlement |
| [10](https://github.com/Catenaris-Labs/deepseek-harness-fork/issues/10) | An ordinary Web stop between a prompt's claim and its `user/message` loses the accepted prompt | await interleavings | The original loses the input. The patched Host restores it in all 25 in-window stop schedules |

Issue 10 preserves input on ordinary Web stops. Callers that acknowledge a durable discard await its checkpoint. The agent loop logs a failed checkpoint itself; stops, teardown, archive and ACP notifications do not wait for it. Issue 5 seals the execution object and keeps only the signal writable until settlement. Its two certificates cover 256 action combinations and 192 field-write schedules per baseline. [Finding and scope](findings/10-cancel-drops-claimed-prompt/README.md)

The rest of this section is the version 1 analysis of units 1–4.

**Issue 1: arguments and tool name can be rewritten (confirmed, fix recommended).** In four places the documentation says execution arguments and call identity cannot be rewritten. But the execution object is a plain JS object, and `readonly` exists only in the TypeScript types. A plugin that assigns `exec.arguments` or `exec.name` while sidestepping the types can cause the following:

- the arguments that run, and even the tool that runs, differ from what the session log records;
- wrappers run after approval and guards, so a call they rewrite is never reviewed;
- the result observer and the session log, two audit records, contradict each other.

170 of 256 combinations show such a mismatch. Making the two fields non-writable when the execution object is created removes every difference; the two-line prototype was verified ([evidence/gate/unit4-args/bugs/fix-freeze-identity.diff](evidence/gate/unit4-args/bugs/fix-freeze-identity.diff)). Upstream treats plugins as trusted code, and no current plugin does this. So this is not an externally exploitable vulnerability; it is a gap between what the documentation states and what the runtime enforces.

**Issue 2: calls that are bound to fail still go through policy and approval (needs confirmation).** A call with no executable definition is not rejected up front. It goes through policy, approval and guards first, and only then fails with `UNKNOWN_TOOL`. A user can therefore be asked to approve a tool that does not exist or has been restricted away, and the call will not run even if approved. This happens in three places:

- a direct call to a tool that does not exist;
- in PTC mode, a direct call to a name that does not exist;
- in a PTC program, a call to a tool that was restricted or replaced mid-program.

A code comment shows this is intentional, but the documentation does not say so. PTC mode also has an asymmetry: a direct call to a visible ordinary tool is rejected before policy runs.

**Issue 3: inconsistent documentation (needs confirmation).**

- The glossary says scopes are "two levels, flat" and that scoped registrations do not inherit down. The code and the subsystem docs, however, let an agent inherit a preset scope's registrations and restrictions, and production does build that chain. A model following the glossary disagrees with the code on 12,320 cases.
- A preset scope's `allow` restriction hides tools the preset registered itself: the preset sees them, the agents under it do not. Two passages in the docs disagree about this. In production only agent scopes call `restrict`, so it does not trigger today.
- One pipeline document says all three waterfalls "may transform a call", which contradicts the four passages cited in Issue 1.

**Observation: programmatic calls without a snapshot.** A call made outside AgentLoop without a step snapshot runs the new definition if the tool is replaced under the same name after policy has allowed it. The documentation makes no promise for such calls. Upstream currently makes them only from the experimental `cua-mcp` package.

#### Where the documentation is ambiguous

Here the documentation allows two readings and both builds follow only one, so these are not bugs. Each reading is written as a rule and run on the real code; which one is intended is for the authors to decide.

**Q1. Should an unknown tool ever prompt for approval?** The documentation leaves the lookup order open. On both pinned versions, a policy that asks for approval can reach the approval responder for an unknown tool. The tool body never runs. The early-rejection reading rejects 600 of 21,000 inputs on each version. The dispatch-time reading accepts all 21,000. The unit 1 probe records whether the approval responder receives a request. This test does not render a browser dialog.

**Q2. Which takes precedence if approval is rejected during cancellation?** On each version, 240 inputs reached the approval responder during cancellation. The service recorded `cancelled` every time. No case reached the `rejected` branch that would distinguish the two priorities. The question remains open.

**Q3. May extensions change a call’s identity?** In 256 cases on the original pipeline, the immutable-identity reading rejects 170. Even the reading that permits changes by three waterfalls rejects 39 of those cases. The guard changed the arguments in 16 and the tool name in 23. Both readings accept all 256 patched cases. The guard failures belong to issue #5.

**Q4 and Q5. What can a child scope inherit from its parent?** Suppose a parent registers a tool and then sets an empty allowlist. The parent can still see its own tool. The child inherits the parent's restriction, so the child cannot see that tool. On each version, the scope-chain reading accepts all 89,063 histories. The glossary's flat reading rejects 12,320. A reading that lets the child inherit the parent's exemption for its own tools rejects 542. The flat and chain readings can require different visible tool sets, so neither implies the other.

**PTC lookup order.** On each version the early-rejection reading rejects 2,640 of 7,488 cases. A missing root name accounts for 2,496. A child tool restricted or replaced mid-program accounts for 144. Dispatch-time lookup accepts all cases.

**Programmatic calls without a snapshot.** On each version, the documented rules accept all 32 cases. Extending prepared identity to calls without a snapshot rejects six. In each case the replacement both runs and renders the result.

### 3.3 Limitations

Under the current smh workflow, all units 1–52 and side-lookup have completed every step: numbered rules with upstream sources, source traces pinned on both versions, model comparison with the real code, independent judges on both versions and three-way mutation testing with every surviving change explained. Each unit's model follows the original `2e39e70`, bugs included, and the fork `254a15c` is its `fixed` variant; every numbered rule is a Lean theorem in `UnitN/Spec.lean`, proved where it holds and, where the original breaks it, disproved on the original model with the counterexample the real code reproduces and proved on the `fixed` variant (377 rule theorems, 26 of them disproving a rule on the original, across 15 units). Rules observed only through the Web or a real Host are compared and judged on the recorded observation of that suite; for the 14 units without a component entry the suite is also the implementation that mutation testing changes. [Progress by unit](docs/SMH-ALIGNMENT.md)

Units 1–4 establish the original gate and lookup results above. The following limits apply to those units. Later Host, PTC and concurrency checks are listed in the [specification inventory](docs/LEAN-MODEL-COVERAGE.md).

- the real PTC Node runtime (subprocesses, sandbox, timeouts);
- concurrency and interleaving: smh replays each case sequentially from a fresh state;
- result handling after `tools/post-execute`;
- conditional activation (`when`) and scope re-parenting when a preset is upgraded;
- rewriting identity fields at runtime. A later differential in unit 4 checks `callId`, root ID, `agent`, tool set and parent references for ordinary Native calls and one level of PTC sub-calls, but not a plugin rewriting them after approval.

Whether any particular policy plugin is written correctly is also out of scope; their answers are treated as external inputs in the models.

### 3.4 Recommendations

Upstream reporting is on hold; the findings are tracked internally in [summary.md](summary.md). If they are reported later:

1. Report Issue 1 upstream, with the two-line fix and the smh reproduction steps.
2. Ask upstream whether Issue 2 is intended. If it is, document it; if not, make calls without an executable definition fail before policy.
3. Ask upstream to reconcile the conflicting documentation in Issue 3.

---

## Repository layout

The top level separates artifacts by role. Inside each role, folders are grouped by topic and then by unit; a unit keeps the number used throughout the reports.

| Directory | What it holds |
|---|---|
| [spec/](spec/README.md) | Rules written from the official documentation, one file per unit (`spec/<topic>/<unit>.md`), and the property registry [`spec/properties.json`](spec/properties.json) |
| [lean/model/](lean/README.md) | The shared semantic model: `Model/*.lean` holds types and executable definitions, `Model/Proofs/*.lean` the theorems and refinements about them, `Replay.lean` the executable that replays recorded traces |
| [lean/properties/](lean/README.md) | One Lean package per unit (`lean/properties/<topic>/<unit>/`): `UnitN/Model.lean` is the unit's own model, `UnitN/Proofs.lean` its proofs, `Replay.lean` the executable the implementation checks call |
| [lean/smh/](lean/smh/) | The vendored smh library, pinned by [smh.rev](smh.rev) |
| [upstream/](upstream) | Git submodule pinning the verified commit in [the lab’s public harness fork](https://github.com/Catenaris-Labs/deepseek-harness-fork) |
| [evidence/](evidence/README.md) | Checks against the real implementation: the original reference revision (`evidence/baseline/`), shared drivers and checks (`evidence/shared/`), and each unit's probes, tests and patches (`evidence/<topic>/<unit>/`) |
| [findings/](findings/README.md) | The ten specifications the implementation violates, one folder each |
| [docs/](docs/) | [PROPERTIES.md](docs/PROPERTIES.md) (generated traceability from each property to its rules, theorems, evidence and result), [LEAN-MODEL-COVERAGE.md](docs/LEAN-MODEL-COVERAGE.md), [EVENT-ATOMICITY.md](docs/EVENT-ATOMICITY.md), [TRUST-BASE.md](docs/TRUST-BASE.md), [PLAN.md](docs/PLAN.md), and [history/](docs/history/README.md) with the original per-unit reports |
| [summary.md](summary.md) | What the Lean proofs establish, and the ten specifications the implementation violates (in Chinese) |
| [site/](site/index.html) | The project website, a single bilingual page published to GitHub Pages by [pages.yml](.github/workflows/pages.yml) |
| [check.sh](check.sh) | Runs every check in one go: baseline, Lean build and axiom audit, coverage, property registry, recordings, crash prefixes, certificates and component diffs |

Where to look:

| Question | Place |
|---|---|
| Which rules should the system follow? | `spec/<topic>/<unit>.md` |
| How is the system described mathematically? | `lean/model/Model/` and each unit's `UnitN/Model.lean` |
| Which properties are proved, and by which theorems? | [docs/PROPERTIES.md](docs/PROPERTIES.md), then `Model/Proofs/` or `UnitN/Proofs.lean` |
| Which properties fail on the implementation? | [findings/](findings/README.md) and part two of [summary.md](summary.md) |
| How were model and implementation compared? | `evidence/<topic>/<unit>/` and `evidence/shared/` |
| What did a unit's original investigation find? | `docs/history/<topic>/<unit>.md` |

Files of one unit, by role:

| Role | Location |
|---|---|
| Rules from the documentation | `spec/<topic>/<unit>.md` (24 units; the others state their rules in the history report) |
| Semantic model | `lean/properties/<topic>/<unit>/UnitN/Model.lean` |
| Proofs | `lean/properties/<topic>/<unit>/UnitN/Proofs.lean` |
| Replay executable | `lean/properties/<topic>/<unit>/Replay.lean` |
| Input space, probe and smh configuration | `evidence/<topic>/<unit>/domain*.json`, `probe.ts`, `smh.json` |
| Integration tests and component comparisons | `evidence/<topic>/<unit>/*.e2e.ts`, `compare-*.mjs`, `run.sh` |
| Triage, reviewed baselines, trace links, mutation patches | `evidence/<topic>/<unit>/triage.py`, `baseline*.json`, `trace.json`, `bugs/` |
| Verified fixes | The `upstream/` submodule pins the lab’s harness commit. Unit directories retain diff snapshots for earlier findings and independent reproductions. |
| Original report | `docs/history/<topic>/<unit>.md` |

Raw smh reports (`report*.json`) and mutation logs (`mutate.*`) are not committed; generate them locally with the commands below. Per-unit reports are in Chinese only for now.

### Units by topic

**gate** · Tool-call gate, visibility and call identity

| Directory | Contents |
|---|---|
| [unit1-gate/](docs/history/gate/unit1-gate.md) | Unit 1: policy, approval, guards and cancellation for one call |
| [unit2-visibility/](docs/history/gate/unit2-visibility.md) | Unit 2: scopes, inheritance, restrictions and step snapshots |
| [unit3-ptc/](docs/history/gate/unit3-ptc.md) | Unit 3: direct calls and sub-calls in code mode |
| [unit4-args/](docs/history/gate/unit4-args.md) | Unit 4: consistency of execution, session log and result observers |
| [unit12-tool-removal/](docs/history/gate/unit12-tool-removal.md) | Follow-up: active tool removal and projection service withdrawal |
| [unit26-call-identity/](docs/history/gate/unit26-call-identity.md) | Execution and audit identity of a tool call |
| [unit37-hook-identity/](docs/history/gate/unit37-hook-identity.md) | Call identity and approval binding for trusted plugins |
| [unit49-tool-contract/](docs/history/gate/unit49-tool-contract.md) | Tool contract selection at a pinned version |
| [side-lookup/](docs/history/gate/side-lookup.md) | Side check: registry changes between preparation and execution |

**isolation** · Sandbox, network, session authorization and PTC limits

| Directory | Contents |
|---|---|
| [unit6-sandbox-failure/](docs/history/isolation/unit6-sandbox-failure.md) | Unit 6: fail-closed Bash sandbox startup, Lean model and process integration checks |
| [unit7-session-isolation/](docs/history/isolation/unit7-session-isolation.md) | Unit 7: session-scoped write grants, revocation and retained policies |
| [unit8-network-isolation/](docs/history/isolation/unit8-network-isolation.md) | Unit 8: loopback port allowlist for native Bash under macOS Seatbelt |
| [unit24-web-identity/](docs/history/isolation/unit24-web-identity.md) | End-to-end: owner and viewer boundaries for approvals and file downloads |
| [unit25-revocation/](docs/history/isolation/unit25-revocation.md) | Session revocation, downloads in progress, running jobs, and content-version consistency |
| [unit44-ptc-budgets/](docs/history/isolation/unit44-ptc-budgets.md) | Node PTC output budgets and run deadlines |
| [unit50-ptc-network/](docs/history/isolation/unit50-ptc-network.md) | Node PTC, the pinned resource proxy and non-loopback destinations |
| [unit51-ptc-admission/](docs/history/isolation/unit51-ptc-admission.md) | Node PTC startup and host callback limits |

**approval** · User approval and Auto review

| Directory | Contents |
|---|---|
| [unit5-approval-binding/](docs/history/approval/unit5-approval-binding.md) | Unit 5: per-call approval binding and late replies after cancellation |
| [unit9-web-approval/](docs/history/approval/unit9-web-approval.md) | Follow-up: Web approvals under concurrent calls and connection recovery |
| [unit10-auto-review-switch/](docs/history/approval/unit10-auto-review-switch.md) | Follow-up: mid-turn Auto review selection and pre-dispatch cancellation |
| [unit11-auto-review-reload/](docs/history/approval/unit11-auto-review-reload.md) | Follow-up: same-turn execution through Auto review plugin reload |
| [unit15-approval-recovery/](docs/history/approval/unit15-approval-recovery.md) | End-to-end: Web approval recovery, competing windows, and late replies |
| [unit16-auto-review-failure/](docs/history/approval/unit16-auto-review-failure.md) | End-to-end: Auto review failures, manual approval, and independent review of subsequent calls |
| [unit23-approval-host-crash/](docs/history/approval/unit23-approval-host-crash.md) | End-to-end: stale approval replies and approval audit after a Host crash |
| [unit52-ptc-child-consent/](docs/history/approval/unit52-ptc-child-consent.md) | Independent approval of a PTC parent program and its child tools |

**turns** · Prompts, queue, stopping and model retries

| Directory | Contents |
|---|---|
| [unit13-prompt-dedup/](docs/history/turns/unit13-prompt-dedup.md) | End-to-end: prompt deduplication under concurrency and lost responses |
| [unit14-queue-claim/](docs/history/turns/unit14-queue-claim.md) | End-to-end: queue edits, removals and steering racing with claim |
| [unit17-stop-boundary/](docs/history/turns/unit17-stop-boundary.md) | End-to-end: stopping before dispatch, active Bash cancellation, and late model output |
| [unit18-model-stream-retry/](docs/history/turns/unit18-model-stream-retry.md) | End-to-end: model stream failure, retry, output limits, and cancellation |
| [unit42-manual-retry/](docs/history/turns/unit42-manual-retry.md) | Provider failure, stop and manual retry |
| [unit43-external-stop/](docs/history/turns/unit43-external-stop.md) | Stopping an external tool that ignores cancellation |
| [unit46-stop-crash-redelivery/](docs/history/turns/unit46-stop-crash-redelivery.md) | Disconnect, same-request redelivery, stop and crash combined |

**recovery** · Crash recovery, tool results and background jobs

| Directory | Contents |
|---|---|
| [unit19-tool-job-results/](docs/history/recovery/unit19-tool-job-results.md) | End-to-end: parallel Native and Node PTC results and background job ownership |
| [unit20-result-stream-recovery/](docs/history/recovery/unit20-result-stream-recovery.md) | End-to-end: reply and tool-result recovery across reconnect, reload, and session changes |
| [unit21-host-crash-recovery/](docs/history/recovery/unit21-host-crash-recovery.md) | End-to-end: Host crash recovery, durable prompt loss after claim, and unknown tool outcomes |
| [unit32-call-restart/](docs/history/recovery/unit32-call-restart.md) | Continuing a session and restoring tool cards after restart |
| [unit33-interrupted-step/](docs/history/recovery/unit33-interrupted-step.md) | Recovering an unwritten second result when a turn reuses a callId |
| [unit34-unstarted-step/](docs/history/recovery/unit34-unstarted-step.md) | A declared but unstarted second step reusing a callId |
| [unit38-job-host-crash/](docs/history/recovery/unit38-job-host-crash.md) | Background jobs across a Host crash |
| [unit39-torn-result/](docs/history/recovery/unit39-torn-result.md) | Torn logs and re-proposal after an unknown result |
| [unit40-job-follow/](docs/history/recovery/unit40-job-follow.md) | Resuming background output after disconnect |

**agents** · Child agents and call ID reuse

| Directory | Contents |
|---|---|
| [unit27-concurrent-lineage/](docs/history/agents/unit27-concurrent-lineage.md) | Concurrent agents and PTC call lineage |
| [unit28-sibling-agents/](docs/history/agents/unit28-sibling-agents.md) | Ownership of child calls under one parent agent |
| [unit29-sibling-cancel/](docs/history/agents/unit29-sibling-cancel.md) | Cancellation and late results when sibling sessions reuse a call ID |
| [unit30-child-rewake/](docs/history/agents/unit30-child-rewake.md) | Rewaking a cancelled child session that reuses a call ID |
| [unit31-same-turn-calls/](docs/history/agents/unit31-same-turn-calls.md) | Reusing a tool call ID within one turn |

**ui** · Web pagination of tool cards and history

| Directory | Contents |
|---|---|
| [unit35-paged-card/](docs/history/ui/unit35-paged-card.md) | Paged recovery of an unstarted tool card |
| [unit36-paged-unknown/](docs/history/ui/unit36-paged-unknown.md) | Paged recovery of an unknown result for an executed tool |
| [unit41-live-pagination/](docs/history/ui/unit41-live-pagination.md) | Long-history pagination with live messages |

**delivery** · File delivery

| Directory | Contents |
|---|---|
| [unit22-file-delivery/](docs/history/delivery/unit22-file-delivery.md) | End-to-end: file delivery ownership, preview and download, failures, and cold restart |
| [unit45-large-delivery/](docs/history/delivery/unit45-large-delivery.md) | Whole-file read limits for large deliveries |
| [unit47-helper-delivery/](docs/history/delivery/unit47-helper-delivery.md) | Delivery through the local controlled file service |
| [unit48-desktop-handoff/](docs/history/delivery/unit48-desktop-handoff.md) | Handoff of deliveries to the macOS desktop app |

## Shared model and recorded checks

Every registered encoded protocol has a companion that consumes arbitrary session or routed Host events. All 52 units and side-lookup have at least one such full-event execution. Of the 61 full-event refinements, 18 project directly and 43 keep a smaller domain state alongside the unit state. The latter execute the original unit transition on a recognized input and recover the unit view from the domain on external events such as restart. Lean checks each decoder for soundness and coverage of its encoder. The extra state can be necessary. Two calls with the same empty callback list can respond differently to the next callback depending on whether a declaration exists. [Execution and counterexample](lean/model/Model/ProtocolExecution.lean) · [Per-unit inventory](docs/LEAN-MODEL-COVERAGE.md#protocol-consumers)

The inventory includes 58 protocols on encoded inputs and 50 component refinements. Each encoded protocol has a theorem for every finite routed Host history. For each component, Lean proves that substituting its public model preserves the complete Host state after every prefix for clients that use its declared interface. Clients may inspect the current Host, select inputs from the component’s public state, and publish new Host actions. Concrete and abstract installations issue identical sequences of Host actions. Replaying those actions in the original Host reconstructs its state, including on histories containing only native events. Per-session installations additionally accept explicit local input and model persistence, process restart, or retirement of an invocation. Eight component proofs independently decode native input and compare a concrete replay with an existing Host field. Unit 15 proves why browser generations require gateway input: two different mounts leave identical journal states, yet accept different future replies. The inventory keeps these guarantees separate. [Host composition](lean/model/Model/HostContext.lean) · [Per-specification theorems](docs/LEAN-MODEL-COVERAGE.md#protocol-consumers)

Live text requires a declared, running occurrence with no settled result. A PTC timeout also requires a running occurrence. An early timeout cannot close the callback channel of a future declaration. A registered background job has its own lifetime. A real Web Host test stops the initiating child, appends to the same owned job, settles it, and checks that further appends preserve the buffer. An empty append also preserves it. Cold restart drops the in-memory producer. Client pages and journal observations can still arrive during recovery. [Admission rules](lean/model/Model/Session.lean) · [Lifetime proofs](lean/model/Model/FullSession.lean) · [Web Host regression](evidence/shared/system-stop.e2e.ts)

For registered calls with a fixed occurrence and approval ID during an observation, projecting the Host journal reproduces the decisions, child phases and selected inbox of `Model.system` after every trace of replies, claims, stops and completions. With ID reuse, a separate theorem covers every routed session event after stopping a pending child. Its cancelled card and approval persist, and its parent can receive only an aborted notice or no notice. [Journal projection](lean/model/Model/JournalSystem.lean) · [Stop under reuse](lean/model/Model/RetiredCall.lean)

The session also models batch admission and execution identity. The original batch writer can produce unreadable history. The repaired writer rejects the entire duplicate batch before dispatch. For trusted field assignments, the model derives the tool body and result observer's name and arguments and compares them with the declaration. Unit 4 certifies all 256 plugin-action combinations on each baseline. [Execution policies](lean/model/Model/SessionExecution.lean) · [Unit 4](docs/history/gate/unit4-args.md)

The Host routes each event to a session. Within the session, a declaration is addressed by turn, step and tool-call ID. Approval replies carry an approval ID. A single cold transition restores outstanding inbox claims, settles pending approvals by their original IDs, and closes missing results using the same occurrence's start or declaration. The session also tracks an open file response across path replacement. Lean proves that late messages for an old occurrence preserve the newer occurrence and its approval. For every finite chain of fresh PTC child occurrences, each child records its immediate parent and inherits the root. Unit 27 exercises registered compositions through depth four in a real Web Host. For a policy requiring consent at each level, a missing grant prevents the write. Six identifier domains require explicit construction from wire strings. [Session semantics and proofs](lean/model/Model/Session.lean) · [PTC regression](docs/history/agents/unit27-concurrent-lineage.md) · [Identifier checks](evidence/shared/check-lean-models.py)

The restricted-command model tracks runner stages, grants at launch, TCP proxy routes, published files and open responses. Stopping a pending child prevents that occurrence from issuing further writes or proxy forwards after any routed suffix. The production HTTP differential checks 1,408 schedules, computing SHA-256 from the input bytes in Lean. A second machine distinguishes the open file descriptor, the current inode at the path, and the copied snapshot. A local file and TCP peer reproduce its predictions after every operation in 720 permutations of replacement, overwrite, capture, send from either source, and half-close. Unit 7 tests directory enforcement against actual writes. Unit 8 tests native Seatbelt rules against two loopback servers. The proofs cover these observable interfaces. The probes exercise the installed OS on the listed configurations. [Service proofs](lean/model/Model/ServiceLaws.lean) · [Descriptor model](lean/model/Model/DescriptorIO.lean) · [Deployment results](docs/LEAN-MODEL-COVERAGE.md#受限执行与文件服务的部署回归)

The lower-level file-server model tracks an inode table, the directory entry, accepted TCP writes, unread bytes and reader EOF. A Host write enters this process only for the configured file and an admitted command; a successful forward to the configured peer queues the held file's bytes. Induction covers every finite sequence and arbitrary byte values, read limits and intermediate Host events. A separate loopback test checks 720 send/read/FIN schedules at 4,320 checkpoints, including FIN while bytes are still unread. For Unit 1, Lean exhausts all 21,000 inputs with up to three guards and compares all seven recorded output fields with the model’s late tool-lookup policy. For Units 7 and 8 the real probes also supply total Lean functions, checked by case analysis on all 24 workspace and 80 macOS Seatbelt configurations. [Process and Host boundary](lean/model/Model/ProcessIO.lean) · [Kernel-checked recordings](evidence/shared/check-kernel-recordings.py)

Eight suites run the same schedules on a clean build of `2e39e70` and the patched Host or components. Each baseline supplies 2,909 traces and 16,785 checkpoints. The SDK approval, queue-claim published-job lifetime and Web Host stop recordings agree across versions. The differing schedules are card ID reuse (136/176), claimed-prompt recovery (60/180), the combined inbox and approval recovery cut (630/1,416), and a missing start in the cold card header (2/4). The driver checks the exact case sets. Other component comparisons and browser suites have the baselines listed in the inventory. [Dual-baseline driver](evidence/shared/check-recorded-cases.py) · [Web Host fixture](evidence/shared/system-stop.e2e.ts)

**Crash consistency.** Persistence can expose any record prefix of a session log: complete batches and, for JSONL, the complete records of a torn final frame. Cold open appends its repair as one more batch, which can itself be torn. For each baseline, a sweep takes the final logs of the 60 Web Host stop schedules (parent and child sessions), the six steering scenarios and the 60 await-interleaving schedules. It cold-opens every record prefix and every partial repair with that build's own `openTurnClosers` and inbox projection. It then checks that turns close, approvals have decisions, declared calls have results, reopening adds nothing, accepted prompts survive unless the user deleted them, and job registrations are settled. The patched scan checks the jobs-local resume hook as well as turn repair. It requires zero torn steering moves, unsettled jobs and claims lost after cancellation (issues 8–10). The original scan finds 200 lost claims after cancellation, alongside the claimed-prompt loss of issue 2 (627) and the open approvals of issue 6 (305). Any other violation fails the check. A per-event inventory records which operations write several records, whether an `await` separates them, and the evidence for each. [Event atomicity](docs/EVENT-ATOMICITY.md) · [Sweep](evidence/shared/crash-prefix-sweep.ts)

**Await interleavings.** The shared model treats each event as one step, while the Host suspends some operations at `await`s and serves other requests meanwhile. A real Web Host test pauses a prompt at each of the five `await`s between its claim splice and its `user/message`, and inside prompt admission. While it is paused, the test completes new prompts, steering prompts, same-ID retries, queue steering and stops, then releases it. The Lean model replays all 60 schedules on both baselines and matches every settled queue, admitted message, turn ending and retry receipt. Every schedule without a stop settles as if the other requests arrived after the prompt was recorded (`window_without_stop_linearizes`). The original loses the target on all 25 in-window stops (`stop_in_window_not_linearizable`). The patched Host returns it to its lane before closing the step or turn. All 25 then settle like stopping before the claim (`restoring_cancel_is_cancel_before_claim`). The other 35 schedules agree across builds. [Interleaving model](lean/model/Model/AwaitWindow.lean) · [Web Host test](evidence/shared/await-interleavings.e2e.ts) · [Issue 10](findings/10-cancel-drops-claimed-prompt/README.md)

**Bounded liveness.** Four Lean properties say what happens once the environment supplies one event from a named set. After any history and a restart, an accepted prompt is queued or recorded, and one normal turn records it. An answer, a stop of the owning call or a restart decides a pending approval, and the decision never changes afterwards. A stopped call ends aborted at the next finish or restart. A background job settles at settlement or restart and ignores later output. Where the builds differ, the original baseline has a counterexample theorem. None of the properties assumes that the environment eventually acts. [Liveness](lean/model/Model/Liveness.lean)

To inspect which upstream source and rules a unit cites, generate its local trace view.

```sh
../semantic-modeling-harness/bin/smh trace view evidence/gate/unit1-gate/trace.json --root upstream --out /tmp/unit1-trace.html
```

### Scope of the semantic model

In scope: the tool-call gate, visibility, PTC, approvals, queues and claims, turn and step boundaries, cold recovery, child agents and PTC lineage, background job lifetimes, file delivery, restricted command admission, loopback networking, and Web tool cards. These have Lean models connected to the shared session and Host journal, with real-implementation evidence on both baselines wherever the patches differ.

Out of scope: context compaction, the content and timing of model streams, remote access and SSH filesystems, settings, plugin behavior other than call identity, and the Windows PowerShell tool. Sandboxing is modeled at its admission and process I/O interfaces. Kernel and filesystem implementations are assumptions listed in the trust base, as are the Linux and Windows sandbox backends, which have no deployment certificate. Finite-domain kernel certificates cover units 1, 4, 5, 7, 8, 21, 23, 25 and 31; the other units rely on proofs, recordings and differentials.

The journal-to-system projection assumes that a call's public ID equals its tool-call ID, that approval tickets are unique within a session, and that claims come from one inbox; ID reuse is proved separately at the session level. [Trust base](docs/TRUST-BASE.md)

## Reproduction

You need Git, Node.js 24.9 or later, Python 3, and Lean 4.36.0 (install with [elan](https://github.com/leanprover/elan) and make sure `lake` is on your `PATH`).

From the repository root, initialize the public harness submodule, install its dependencies and fetch smh:

```sh
sh evidence/baseline/init-submodule.sh
(cd upstream && npx -y pnpm@11.28.5 install --frozen-lockfile)

git clone https://github.com/Catenaris-Labs/semantic-modeling-harness.git ../semantic-modeling-harness
git -C ../semantic-modeling-harness checkout --detach "$(cat smh.rev)"
```

Then build a unit's Lean package and run its check from the unit's evidence folder. For unit 1:

```sh
(cd lean/properties/gate/unit1-gate && lake build)
cd evidence/gate/unit1-gate
../../../../semantic-modeling-harness/bin/smh check smh.json \
  --semantics '../../../lean/properties/gate/unit1-gate/.lake/build/bin/unit1-semantics late' \
  --report report.late.json
```

The commands and expected results for the other units are in each unit's report under `docs/history/`. Mutation testing uses isolated workspace copies when possible and restores any files it has to edit in place. Keep `upstream/` unchanged while it runs.

The original Host is pinned in [original.rev](evidence/baseline/original.rev). The repaired Host is pinned by the Git entry for [upstream/](upstream). To compare the fixes and run the checks from the repository root:

```sh
git -C upstream log --oneline --reverse "$(cat evidence/baseline/original.rev)..HEAD"
./check.sh
```

New fixes and their TypeScript tests belong in the lab harness repository. Publish the harness commit there first, then stage the new `upstream/` pointer in proof and run the checks before committing that pointer.

`check.sh` checks the submodule revision, clean source tree and ancestry, builds every Lean unit, audits theorem dependencies in the shared model and all 53 unit packages, checks shared refinements, builds the original and patched Hosts using the installed workspace pnpm and its offline store (cached by revision, see below), replays eight suites and checks cold delivery across torn queue moves on both baselines, sweeps every record prefix of the recorded Host logs through each baseline's cold repair, and runs the component comparisons. Unit 1 and 7 kernel certificates run by default, as does the Unit 8 Seatbelt certificate on macOS. Unit 8 certifies only the macOS Seatbelt reference profile. The pinned upstream provider also ships Linux bwrap and Landlock, and the Windows restricted-token/ACL runner. Those backends have no corresponding deployment certificate here. On other platforms the run prints `SKIPPED` and lists the certificate in its closing summary. Use `REQUIRE_ALL_CERTIFICATES=1 ./check.sh` to require it. [Upstream runner selection](https://github.com/deepseek-ai/deepseek-harness/blob/2e39e70496aa02986ca6a820c5d497e816b69d7e/packages/sandbox/sandbox-local/README.md#runner-selection) · [Environmental assumptions and evidence](docs/TRUST-BASE.md)

The built Hosts are cached by Git revision in `~/.cache/deepseek-harness-proof/hosts/` (about 6 GB for the two baselines; `HOST_CACHE=<dir>` moves it). A cached Host is reused only when its recorded revision and Node version match; before each run its checkout is reset with `git checkout --force` and `git clean -fd`, which keeps the ignored dependencies and build outputs, and must then pass the same clean-tree check as a fresh build. Hosts for other revisions are removed unless another check holds them. `HOST_CACHE=off ./check.sh` builds fresh temporary Hosts as before. The original baseline records in a child process while the patched baseline records; the two share no Host, directory or port, and their outputs are compared only after both finish. The Lean refinement, property, kernel certificate and component checks also run alongside the recordings. Output from parallel parts prints after the recordings, each section reports its duration, and the run ends with the total. With a warm cache a full run takes about three minutes on the reference machine, compared with about twelve without the cache or the parallel stages.

The default run also certifies production batch handling (31), queued request and approval recovery (21, 23), file version responses (25) and SDK approval binding (5). Each affected unit is measured separately on both builds. [Input domains and limits](docs/LEAN-MODEL-COVERAGE.md#新增有限域证书)

Additional finite-domain, mutation and browser suites have individual commands in the unit reports.
