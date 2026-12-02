# A-tier mutation results

smh `a1f8d71`, measured on 2026-11-30. Each trial uses its own temporary copy of original TypeScript `2e39e70`. The probe verifies that module resolution stays inside that source tree. A patch is applied in the direction stored in the repository. The unit 4 freeze prototype is a forward fix. All other hand-written patches inject a fault. Side reuses the unit 2 snapshot patch with a different probe. [Runnable driver](../evidence/shared/mutate-a-tier.py)

Each of the three hand-patch columns uses the same exhaustive domain and original implementation. Unit 1 uses dispatch-time lookup, unit 2 scope-chain visibility, unit 3 late lookup, unit 4 frozen identity, and side the documented snapshot guarantee. The unit 4 model reuses the original-semantics function from its runtime certificate. The judge columns in that unit use a fresh smh report for the 170 authorised original refusals. `fixes-known` means the oracle noticed the removal of a recorded failure. It counts as detection of the change. An equivalent compilation is excluded from the score.

Historical measurements with smh `67df033` (archived 2026-11-21) detected 22/25 injected bugs across units 1–4. The previously reported valid generated-mutant scores for units 1–3 were 33/60, 39/48 and 15/27, respectively. The original unit 4 argument fixture detected 4/19 at that time. The additional identity fixture detected 9/19 in its 2026-11-23 report and again on smh `a2fdf59`. The current source table specifies the probe and domain actually used. [Historical unit reports](history/gate/)

## Hand-written patches

| Unit | Forward patch | Model | Judge | Both | Which detects the change |
| --- | --- | --- | --- | --- | --- |
| 1 | `bug-approved-skips-guards` | killed | killed | killed | both |
| 1 | `bug-ask-ignores-agent` | killed | killed | killed | both |
| 1 | `bug-cancellation-beats-denial` | killed | killed | killed | both |
| 1 | `bug-last-guard-wins` | killed | killed | killed | both |
| 1 | `bug-no-entry-abort-check` | survived | survived | survived | neither |
| 1 | `bug-no-recheck-before-dispatch` | killed | killed | killed | both |
| 1 | `bug-only-two-guards` | killed | killed | killed | both |
| 1 | `bug-wrapper-masks-unknown` | killed | survived | killed | model only |
| 2 | `bug-allow-hides-deny` | killed | killed | killed | both |
| 2 | `bug-farther-shadows-nearer` | survived | survived | survived | neither |
| 2 | `bug-own-not-exempt` | killed | killed | killed | both |
| 2 | `bug-own-restrictions-only` | killed | killed | killed | both |
| 2 | `bug-restrict-own-names` | killed | killed | killed | both |
| 2 | `bug-snapshot-by-name` | killed | killed | killed | both |
| 2 | `bug-union-of-restrictions` | killed | killed | killed | both |
| 2 | `bug-unknown-not-checked` | killed | killed | killed | both |
| 3 | `bug-binding-ignores-run-over` | survived | survived | survived | neither |
| 3 | `bug-direct-calls-allowed` | killed | killed | killed | both |
| 3 | `bug-reject-ignores-nested` | killed | killed | killed | both |
| 3 | `bug-sdk-ignores-restrictions` | killed | killed | killed | both |
| 3 | `bug-subcall-drops-toolset` | killed | killed | killed | both |
| 3 | `bug-subcall-skips-guards` | killed | killed | killed | both |
| 3 | `bug-subcall-skips-policy` | killed | killed | killed | both |
| 3 | `bug-subcall-without-parent` | killed | killed | killed | both |
| 4 | `bug-no-deep-freeze` | killed | killed | killed | both |
| 4 | `fix-freeze-identity` | killed | fixes-known | killed | both |
| side | `bug-snapshot-by-name` | killed | killed | killed | both |

Among the 25 distinct injected faults, the model detected 22, the judge detected 21 and the combined run detected 22. The table also includes one forward fix and one repeat on the side domain. Across those 27 rows, both oracles detected 23 changes independently, the model alone detected one, the judge alone detected zero, and three survived both.

## Production source mutation

The primary fixtures run both oracles. The additional 16-case unit 4 identity fixture uses its ordinary-call semantic model. The driver lists every production line range and sample seed. Unit 2 samples 8,000 candidates with seed 2 before precondition repair and deduplication. Unit 3 samples 2,000 with seed 4. Other source runs enumerate the complete declared domain.

| Unit | Actual inputs | Changed | Detected / valid | Reached, no difference | Not reached | Reach unknown | Identical compilation | Invalid |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 21,000 | 60 | 33/60 | 20 | 4 | 3 | 0 | 0 |
| 2 | 7,356 | 48 | 39/48 | 6 | 3 | 0 | 0 | 0 |
| 3 | 2,000 | 29 | 15/27 | 9 | 3 | 0 | 2 | 0 |
| 4 | 256 | 19 | 4/19 | 11 | 4 | 0 | 0 | 0 |
| side | 32 | 12 | 5/12 | 7 | 0 | 0 | 0 | 0 |
| 4-identity | 16 | 19 | 9/19 | 6 | 4 | 0 | 0 | 0 |

To reproduce the three hand-patch runs and the source runs, build the pinned Host and Lean executables with `./check.sh`, then run the following from the repository root. The output directory holds the full smh JSON and text reports.

```sh
for unit in 1 2 3 4 side; do
  python3 evidence/shared/mutate-a-tier.py "$unit" /tmp/a-tier-mutations || exit 1
done
```

## Every undetected change

The reach diagnostic concerns execution of the edited statement on this domain. Some paths run a condition without taking the branch changed by the mutant. Only compiler-identical output is labelled equivalent here. The TypeScript check independently transpiles both sources and compares the emitted program. For unit 1, smh could not instrument the block on line 479 or insert a diagnostic at lines 482 and 490. Their reach remains unknown. A surviving change is evidence about this fixture and its observed fields.

| Unit | Oracle | File and line:column on the original | Change | smh diagnostic |
| --- | --- | --- | --- | --- |
| 1 | model | `tools/src/pipeline.ts:195:1` | bug-no-entry-abort-check | reached, no difference |
| 1 | judge | `tools/src/pipeline.ts:195:1` | bug-no-entry-abort-check | reached, no difference |
| 1 | both | `tools/src/pipeline.ts:195:1` | bug-no-entry-abort-check | reached, no difference |
| 1 | judge | `tools/src/pipeline.ts:603:1` | bug-wrapper-masks-unknown | reached, no difference |
| 2 | model | `tools/src/index.ts:203:1` | bug-farther-shadows-nearer | reached, no difference |
| 2 | judge | `tools/src/index.ts:203:1` | bug-farther-shadows-nearer | reached, no difference |
| 2 | both | `tools/src/index.ts:203:1` | bug-farther-shadows-nearer | reached, no difference |
| 3 | model | `tool-executor-ptc/src/ptc.ts:467:1` | bug-binding-ignores-run-over | reached, no difference |
| 3 | judge | `tool-executor-ptc/src/ptc.ts:467:1` | bug-binding-ignores-run-over | reached, no difference |
| 3 | both | `tool-executor-ptc/src/ptc.ts:467:1` | bug-binding-ignores-run-over | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:128:31` | === to !== | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:128:93` | !== to === | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:138:23` | !== to === | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:139:17` | !== to === | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:140:22` | !== to === | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:142:9` | statement deleted | not reached |
| 1 | source | `tools/src/pipeline.ts:145:9` | statement deleted | not reached |
| 1 | source | `tools/src/pipeline.ts:152:16` | && to &#124;&#124; | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:152:19` | ! dropped | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:156:9` | statement deleted | not reached |
| 1 | source | `tools/src/pipeline.ts:160:7` | statement deleted | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:161:11` | ! dropped | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:180:7` | statement deleted | not reached |
| 1 | source | `tools/src/pipeline.ts:272:7` | statement deleted | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:275:5` | statement deleted | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:277:77` | !== to === | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:286:32` | && to &#124;&#124; | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:290:7` | statement deleted | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:291:7` | statement deleted | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:318:87` | === to !== | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:318:91` | constant + 1 | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:343:9` | ! dropped | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:474:21` | !== to === | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:475:28` | !== to === | reached, no difference |
| 1 | source | `tools/src/pipeline.ts:479:85` | false to true | reach unknown |
| 1 | source | `tools/src/pipeline.ts:482:28` | false to true | reach unknown |
| 1 | source | `tools/src/pipeline.ts:490:28` | false to true | reach unknown |
| 2 | source | `tools/src/index.ts:177:7` | statement deleted | not reached |
| 2 | source | `tools/src/index.ts:212:7` | statement deleted | reached, no difference |
| 2 | source | `tools/src/index.ts:216:9` | statement deleted | reached, no difference |
| 2 | source | `tools/src/index.ts:221:9` | statement deleted | reached, no difference |
| 2 | source | `tools/src/index.ts:266:5` | statement deleted | reached, no difference |
| 2 | source | `tools/src/index.ts:275:9` | statement deleted | not reached |
| 2 | source | `tools/src/index.ts:276:9` | statement deleted | not reached |
| 2 | source | `tools/src/index.ts:278:7` | statement deleted | reached, no difference |
| 2 | source | `tools/src/index.ts:290:13` | && to &#124;&#124; | reached, no difference |
| 3 | source | `tool-executor-ptc/src/index.ts:30:133` | false to true | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:466:41` | === to !== | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:466:58` | &#124;&#124; to && | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:466:66` | === to !== | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:468:13` | statement deleted | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:472:17` | > to >= | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:474:13` | statement deleted | not reached |
| 3 | source | `tool-executor-ptc/src/ptc.ts:475:13` | statement deleted | not reached |
| 3 | source | `tool-executor-ptc/src/ptc.ts:490:45` | true to false | identical compilation |
| 3 | source | `tool-executor-ptc/src/ptc.ts:491:26` | false to true | identical compilation |
| 3 | source | `tool-executor-ptc/src/ptc.ts:535:15` | statement deleted | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:544:17` | statement deleted | not reached |
| 3 | source | `tool-executor-ptc/src/ptc.ts:647:75` | true to false | reached, no difference |
| 3 | source | `tool-executor-ptc/src/ptc.ts:649:71` | true to false | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:128:31` | === to !== | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:128:93` | !== to === | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:137:16` | !== to === | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:138:23` | !== to === | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:139:17` | !== to === | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:140:22` | !== to === | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:142:9` | statement deleted | not reached |
| 4 | source | `tools/src/pipeline.ts:145:9` | statement deleted | not reached |
| 4 | source | `tools/src/pipeline.ts:152:16` | && to &#124;&#124; | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:152:19` | ! dropped | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:156:9` | statement deleted | not reached |
| 4 | source | `tools/src/pipeline.ts:160:7` | statement deleted | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:161:11` | ! dropped | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:164:22` | false to true | reached, no difference |
| 4 | source | `tools/src/pipeline.ts:180:7` | statement deleted | not reached |
| side | source | `tools/src/pipeline.ts:275:5` | statement deleted | reached, no difference |
| side | source | `tools/src/pipeline.ts:277:77` | !== to === | reached, no difference |
| side | source | `tools/src/pipeline.ts:279:7` | statement deleted | reached, no difference |
| side | source | `tools/src/pipeline.ts:279:27` | true to false | reached, no difference |
| side | source | `tools/src/index.ts:283:33` | true to false | reached, no difference |
| side | source | `tools/src/index.ts:286:20` | &#124;&#124; to && | reached, no difference |
| side | source | `tools/src/index.ts:290:13` | && to &#124;&#124; | reached, no difference |
| 4-identity | source | `tools/src/pipeline.ts:128:31` | === to !== | reached, no difference |
| 4-identity | source | `tools/src/pipeline.ts:142:9` | statement deleted | not reached |
| 4-identity | source | `tools/src/pipeline.ts:145:9` | statement deleted | not reached |
| 4-identity | source | `tools/src/pipeline.ts:152:16` | && to &#124;&#124; | reached, no difference |
| 4-identity | source | `tools/src/pipeline.ts:152:19` | ! dropped | reached, no difference |
| 4-identity | source | `tools/src/pipeline.ts:156:9` | statement deleted | not reached |
| 4-identity | source | `tools/src/pipeline.ts:160:7` | statement deleted | reached, no difference |
| 4-identity | source | `tools/src/pipeline.ts:161:11` | ! dropped | reached, no difference |
| 4-identity | source | `tools/src/pipeline.ts:164:22` | false to true | reached, no difference |
| 4-identity | source | `tools/src/pipeline.ts:180:7` | statement deleted | not reached |

The hand-written survivors have additional fixture-specific explanations. In unit 1, some calls reach the edited statement, but a batch already cancelled at entry is stopped by its caller. The semantic model alone detects the wrapper accepting an unknown tool. Rule R7 marks the precedence of that wrapper as code-derived and awaiting author confirmation. For unit 2, reversing ancestor order has no effect with just one preset ancestor. In unit 3 the scheduler still checks the run signal before starting the queued child. These explanations apply to the listed interfaces. [Unit 1](history/gate/unit1-gate.md) · [Unit 2](history/gate/unit2-visibility.md) · [Unit 3](history/gate/unit3-ptc.md)

## Units 5–8

Measured on 2026-12-01 with smh `a1f8d71` and the same driver, against a temporary copy of original TypeScript `2e39e70`. Each unit uses its complete declared domain: unit 5 has 576 inputs, unit 6 27, unit 7 24 and unit 8 80. The judge columns run the unit's independent rule judge alone (`--semantics ""`); the model columns run its semantic model alone (`--judge ""`). Every patch injects a fault. [Patches](../evidence/approval/unit5-approval-binding/bugs/) · [Runnable driver](../evidence/shared/mutate-a-tier.py)

| Unit | Patch | Model | Judge | Both |
| --- | --- | --- | --- | --- |
| 5 | `bug-rejected-as-allowed` | killed | killed | killed |
| 5 | `bug-no-cancel-race` | killed | killed | killed |
| 5 | `bug-cancelled-not-audited` | killed | killed | killed |
| 5 | `bug-late-answer-wins` | killed | killed | killed |
| 5 | `bug-abort-keeps-pending` | survived | survived | survived |
| 5 | `bug-server-ignores-call-signal` | survived | survived | survived |
| 6 | `bug-unavailable-runs-raw` | killed | killed | killed |
| 6 | `bug-runner-failure-as-result` | killed | killed | killed |
| 6 | `bug-spawn-failure-generic` | killed | killed | killed |
| 6 | `bug-read-only-unconfined` | killed | killed | killed |
| 6 | `bug-full-access-confined` | killed | killed | killed |
| 7 | `bug-grants-by-session-id` | killed | killed | killed |
| 7 | `bug-dispose-clears-session` | killed | killed | killed |
| 7 | `bug-grants-shared-across-sessions` | killed | killed | killed |
| 7 | `bug-fs-ignores-call-policy` | killed | killed | killed |
| 7 | `bug-denied-write-truncates` | killed | killed | killed |
| 7 | `bug-containment-by-prefix` | survived | survived | survived |
| 8 | `bug-guards-skip-global` | killed | killed | killed |
| 8 | `bug-structured-denial-dropped` | killed | killed | killed |
| 8 | `bug-read-only-unconfined` | killed | killed | killed |
| 8 | `bug-unavailable-runs-unconfined` | killed | killed | killed |

The model and the judge detect the same 18 of 21 patches. No patch separates them on these domains.

| Unit | Production ranges | Detected / valid | Reached, no difference | Not reached | Invalid |
| --- | --- | ---: | ---: | ---: | ---: |
| 5 | `sdk/server/src/server.ts:127-145`, `sdk/protocol/src/transport.ts:126-160, 246-260`, `interaction/user-approval/src/index.ts:243-335` | 25/55 | 19 | 11 | 1 |
| 6 | `shell/bash-sandbox/src/index.ts:89-132` | 9/16 | 6 | 1 | 0 |
| 7 | `sandbox/sandbox-policy/src/index.ts:212-223, 252-268`, `fs/tool-fs/src/write.ts:113-128`, `fs/fs-sandbox/src/index.ts:156-174` | 19/21 | 1 | 1 | 0 |
| 8 | `sandbox/sandbox-local/src/profiles.ts:53-60`, `shell/bash-sandbox/src/index.ts:89-104`, `core/tools/src/index.ts:388-401` | 4/6 | 1 | 1 | 0 |

Unit 5 counts four timeouts and one crash among its detections.

### Why each undetected change survives

- **Unit 5, `bug-abort-keeps-pending` and the transport mutants at lines 138–146 and 249–250.** An abandoned JSON-RPC request rejects its promise at once. A later response resolves a settled promise or finds no entry. The only difference is retained memory, which no decision or audit event shows.
- **Unit 5, `bug-server-ignores-call-signal` and the server mutants at lines 133–135.** The approval service races the call's own signal and settles `cancelled` itself (`user-approval/src/index.ts:320-331`), so the SDK bridge's signal is a second, redundant withdrawal at this entry point.
- **Unit 5, server lines 128 and 139–140.** The probe always owns its agents with approval requests enabled, and its client always answers with a valid outcome. Malformed responses are outside the domain.
- **Unit 5, user-approval lines 323, 326 and 328.** These remove an abort listener or its `once` flag after the race is settled. A settled promise ignores later resolution.
- **Unit 5, not reached.** A signal already aborted before the request (transport 134), a write failure (150–159), an error frame (253–254) and the idle-turn error message (user-approval 248–249) do not occur in this domain.
- **Unit 6, lines 95 and 116.** They change the `denied` flag. S1–S3 do not specify it and the probe does not observe it.
- **Unit 6, lines 101 and 127.** These check cancellation. No input cancels.
- **Unit 6, line 128.** Changing `&&` to `||` only matters when preparation failed before confinement. That failure never reaches this error handler.
- **Unit 6, line 131.** Every error in this domain is a runner spawn failure, so the generic rethrow is not reached.
- **Unit 7, `bug-containment-by-prefix`.** The fixture's roots `workspaceA`, `workspaceB`, `fallback`, `shared` and `extra` do not share a name prefix, so a prefix comparison decides as containment does. A sibling such as `workspaceA-other` would expose it; the domain does not contain one.
- **Unit 7, `sandbox-policy/src/index.ts:253`.** It validates a directory before registration. Every registered directory in the fixture is valid and absolute.
- **Unit 7, `fs-sandbox/src/index.ts:161`.** It rejects writes in read-only mode. S4 covers workspace-write only, and the domain never selects read-only.
- **Unit 8, line 101.** No input cancels the call before launch.
- **Unit 8, line 95.** Full-access execution is refused by the deployment's guard before the executor runs (N3), so the full-access branch is not reached.

## Units 9–52: component comparisons

Measured with smh `a1f8d71` from 2026-12-01. These units compare production components with their Lean model inside a node script. The script now also records smh cases and serves as a live smh implementation, so `smh mutate` runs the unmutated script once to record the inputs and then reruns it live against each mutant. Sources come from `git archive` of original `2e39e70`; built `lib` outputs and dependencies are linked read-only from the original Host, so a fixture reaches a mutant only through source files it imports. [Component driver](../evidence/shared/mutate-component.py) · [Two-version check](../evidence/shared/check-component-judges.py)

| Unit | Patch | Model | Judge | Both |
| --- | --- | --- | --- | --- |
| 9 | `bug-no-replay-on-reconnect` | killed | killed | killed |
| 9 | `bug-result-settles-oldest` | killed | killed | killed |
| 9 | `bug-disconnect-settles-next` | killed | killed | killed |
| 9 | `bug-deliver-once-per-event` | killed | killed | killed |
| 9 | `bug-replay-new-event-id` | crashed | crashed | crashed |
| 13 | `bug-no-recheck-after-preparation` | killed | killed | killed |
| 13 | `bug-history-ignores-queue` | killed | killed | killed |
| 13 | `bug-history-never-refreshed` | killed | killed | killed |
| 13 | `bug-invalid-files-dropped` | killed | killed | killed |
| 13 | `bug-no-early-acceptance-check` | killed | survived | killed |
| 14 changes | `bug-claim-leaves-step` | killed | killed | killed |
| 14 changes | `bug-turn-claims-every-prompt` | killed | killed | killed |
| 14 changes | `bug-edit-moves-to-end` | killed | killed | killed |
| 14 changes | `bug-steer-keeps-queued` | killed | killed | killed |
| 14 changes | `bug-steer-from-next-step` | killed | survived | killed |
| 14 claims | `bug-claim-leaves-step` | killed | killed | killed |
| 14 claims | `bug-turn-claims-every-prompt` | killed | killed | killed |
| 15 | `bug-no-withdrawal` | killed | killed | killed |
| 15 | `bug-sender-only-delivery` | killed | killed | killed |
| 15 | `bug-settled-event-stays-pending` | killed | killed | killed |
| 15 | `bug-retired-stream-decides` | survived | survived | survived |
| 17 | `bug-dispatch-ignores-wrapper-abort` | killed | killed | killed |
| 17 | `bug-no-recheck-before-dispatch` | killed | killed | killed |
| 17 | `bug-no-entry-abort-check` | survived | survived | survived |
| 17 | `bug-stopped-body-reports-success` | survived | survived | survived |
| 18 | `bug-any-code-retries` | killed | killed | killed |
| 18 | `bug-budget-off-by-one` | killed | killed | killed |
| 18 | `bug-budget-per-turn` | killed | killed | killed |
| 18 | `bug-retry-after-cancelled-wait` | killed | killed | killed |
| 18 | `bug-retry-recorded-after-wait` | killed | killed | killed |
| 19 | `bug-kill-settles-completed` | killed | killed | killed |
| 19 | `bug-late-output-retained` | killed | killed | killed |
| 19 | `bug-observer-moves-cursor` | killed | killed | killed |
| 19 | `bug-read-ignores-cursor` | killed | killed | killed |
| 19 | `bug-last-terminal-wins` | survived | survived | survived |
| 20 journal | `bug-cursor-not-advanced` | killed | killed | killed |
| 20 journal | `bug-duplicate-entry-published` | killed | killed | killed |
| 20 journal | `bug-gap-published` | killed | killed | killed |
| 20 frames | `bug-interrupted-retained` | killed | killed | killed |
| 20 frames | `bug-success-not-retained` | killed | survived | killed |
| 23 | `bug-retired-reply-rerouted` | killed | killed | killed |
| 23 | `bug-retired-stream-decides` | survived | survived | survived |
| 23 | `bug-any-peer-answers` | survived | survived | survived |
| 24 interaction | `bug-viewer-may-answer` | killed | survived | killed |
| 24 interaction | `bug-any-peer-answers` | survived | survived | survived |
| 24 interaction | `bug-interactions-not-required` | survived | survived | survived |
| 24 peer | `bug-any-peer-answers` | killed | killed | killed |
| 24 peer | `bug-interactions-not-required` | killed | killed | killed |
| 24 peer | `bug-viewer-may-answer` | survived | survived | survived |
| 28 | `bug-closing-text-dropped` | killed | killed | killed |
| 28 | `bug-closing-text-repeated` | killed | killed | killed |
| 28 | `bug-first-message-wins` | survived | survived | survived |
| 29 | `bug-cancellation-by-call-id` | killed | killed | killed |
| 29 | `bug-dispatch-ignores-wrapper-abort` | survived | survived | survived |
| 29 | `bug-stopped-body-reports-success` | survived | survived | survived |
| 39 framing | `bug-fragment-dropped-between-chunks` | killed | killed | killed |
| 39 framing / physical | `bug-commit-before-decode` | survived | survived | survived |
| 39 physical | `bug-strict-skips-malformed` | killed | killed | killed |
| 39 physical | `bug-rows-after-damage-admitted` | killed | killed | killed |
| 42 | `bug-system-message-admits` | killed | killed | killed |
| 42 | `bug-stopped-turn-continuable` | killed | killed | killed |
| 42 | `bug-earlier-step-failure-counts` | killed | killed | killed |
| 42 | `bug-ending-survives-new-turn` | killed | killed | killed |
| 42 | `bug-unknown-error-continuable` | killed | survived | killed |
| 44 | `bug-admit-after-truncation` | killed | killed | killed |
| 44 | `bug-no-separator-bytes` | killed | killed | killed |
| 44 | `bug-truncated-flag-not-set` | killed | killed | killed |
| 44 | `bug-array-brackets-free` | crashed | crashed | crashed |
| 44 | `bug-diagnostic-not-reserved` | crashed | crashed | crashed |
| 45 | `bug-cap-exclusive` | killed | killed | killed |
| 45 | `bug-cap-one-over` | killed | killed | killed |
| 45 | `bug-oversize-truncated` | killed | killed | killed |
| 47 | `bug-local-fallback` | killed | killed | killed |
| 47 | `bug-lost-transport-empty` | killed | killed | killed |
| 52 | `bug-result-settles-oldest` | killed | killed | killed |
| 52 | `bug-settled-event-stays-pending` | killed | killed | killed |
| 52 | `bug-sender-only-delivery` | survived | survived | survived |
| 31 | `bug-repeated-id-accepted` | killed | killed | killed |
| 31 | `bug-unknown-result-accepted` | killed | killed | killed |
| 31 | `bug-unresolved-call-accepted` | killed | killed | killed |
| 34 | `bug-codes-swapped` | killed | killed | killed |
| 34 | `bug-marker-after-boundary` | killed | killed | killed |
| 34 | `bug-source-dropped` | killed | killed | killed |
| 40 | `bug-lossy-inclusive` | killed | killed | killed |
| 40 | `bug-next-is-cursor` | killed | killed | killed |
| 40 | `bug-ring-over-capacity` | killed | killed | killed |
| 41 redelivery | `bug-prepend-duplicates` | killed | killed | killed |
| 41 windows / redelivery | `bug-append-duplicates` | survived | survived | survived |
| 48 | `bug-index-clamped` | killed | killed | killed |
| 48 | `bug-off-by-one-index` | killed | killed | killed |
| 49 contract | `bug-approved-skips-guards` | killed | killed | killed |
| 49 lineage | `bug-parent-dropped` | killed | killed | killed |
| 49 lineage | `bug-root-resets-to-call` | killed | killed | killed |
| 49 all three | `bug-last-guard-wins` | survived | survived | survived |
| 49 all three | `bug-own-not-exempt` | survived | survived | survived |
| 49 all three | `bug-snapshot-by-name` | survived | survived | survived |
| 26 | `bug-token-per-dispatch` | killed | killed | killed |
| 26 | `bug-denial-skips-post` | survived | survived | survived |
| 26 | `bug-policy-denial-runs-guards` | survived | survived | survived |
| 37 | `bug-token-per-dispatch` | killed | killed | killed |
| 37 | `bug-denial-skips-post` | killed | killed | killed |
| 37 | `bug-policy-denial-runs-guards` | killed | killed | killed |
| 24 policy | `bug-viewer-answers-events` | killed | killed | killed |
| 24 policy | `bug-viewer-reads-files` | killed | killed | killed |
| 24 routes | `bug-viewer-answers-events` | survived | survived | survived |
| 24 routes | `bug-viewer-reads-files` | survived | survived | survived |
| 25 version | `bug-redirect-drops-version` | killed | killed | killed |
| 25 version | `bug-stale-version-served` | killed | killed | killed |
| 25 jobs | `bug-viewer-never-follows-jobs` | killed | killed | killed |

Each unit 20 fixture reaches only its own source file, so the other fixture's patches are not reached and are listed once. The unit 14 claim fixture does not call the queue commands, so the three command patches are not reached there; they are listed under the changes fixture.

The unit 24 routes fixture shares the policy unit's patch set but only sends Fetch requests through the `/api` handler; it never forwards an event or reads a Workspace file, so both classification patches survive there and are killed by the policy fixture.

Units 34 and 35 reproduce issues 3 and 4 on the original, so their mutation runs use the original's report as the baseline and count only further changes. Units 21 and 23 (cold repair, issues 2 and 6) and unit 24's media routes (issue 7) do the same and have no hand-written patches either; their faulty originals are the realistic bug. Unit 22 has no hand-written patches; only generated mutants of the full-file read are run. Unit 35 has no hand-written patches: the original is itself the realistic faulty version, and both oracles reject its 122 affected windows.

Unit 9's `bug-replay-new-event-id` is detected by the fixture's own assertion that a replay keeps its event ID, not by the judge. Unit 13's `bug-no-early-acceptance-check` changes only the answer to an invalid retry under an admitted request ID (question Q13a). The judge's governing reading allows either answer; the model detects the change.

| Unit | Production ranges | Detected / valid | Reached, no difference | Not reached | Invalid |
| --- | --- | ---: | ---: | ---: | ---: |
| 9 | `api/gateway/src/index.ts:521-574, 616-746` | 27/53 | 16 | 10 | 4 |
| 13 | `api/session-controller/src/commands.ts:323-416` | 18/47 | 8 | 21 | 0 |
| 14 claims | `core/agent-loop/src/inbox.ts:108-118, 166-215` | 12/28 | 13 | 3 | 0 |
| 14 changes | `api/session-controller/src/commands.ts:449-520`, `core/agent-loop/src/inbox.ts:139-156` | 27/41 | 5 | 9 | 0 |
| 15 | `api/gateway/src/index.ts:468-501, 521-574, 679-740` | 32/54 | 14 | 8 | 0 |
| 17 | `core/tools/src/pipeline.ts:185-235, 255-300` | 7/19 | 9 | 1 | 0 |
| 18 | `llm/llm-retry/src/index.ts:121-240` | 19/40 | 13 | 8 | 0 |
| 19 | `jobs/jobs-local/src/index.ts:330-345, 486-498, 555-568, 619-660` | 8/36 | 24 | 4 | 0 |
| 20 journal | `api/gateway/src/client/journal-stream.ts:313-345` | 7/13 | 3 | 3 | 0 |
| 20 frames | `api/session-controller/src/client/sessions/assistant-stream.ts:109-220` | 36/67 | 15 | 10 | 0 |
| 23 | `api/gateway/src/index.ts:468-501, 521-574, 685-705` | 23/39 | 10 | 6 | 0 |
| 24 interaction | `api/gateway/src/index.ts:468-501` | 7/10 | 2 | 1 | 0 |
| 24 peer | `api/gateway/src/index.ts:468-501` | 7/10 | 1 | 2 | 0 |
| 28 | `subagent/subagent/src/continuation-messages.ts:141-176`, `assistant-output.ts:22-75` | 10/22 | 8 | 2 | 0 |
| 29 | `core/tools/src/pipeline.ts:140-175, 236-300` | 5/23 | 12 | 6 | 0 |
| 39 framing | `session/session-persistence-jsonl/src/format.ts:417-522` | 23/50 | 13 | 14 | 0 |
| 39 physical | same range | 18/50 | 17 | 15 | 0 |
| 42 | `api/session-controller/src/continuation.ts:9-60` | 23/24 | 0 | 0 | 0 |
| 44 | `ptc-runtime/ptc-runtime-node/src/output-ledger.ts:5-70` | 33/39 | 6 | 0 | 0 |
| 45 | `api/workspace-files/src/index.ts:303-319`, `fs/fs-local/src/index.ts:198-222` | 7/19 | 5 | 7 | 0 |
| 47 | `ssh/fs-ssh/src/index.ts:66-68, 116-123` | 1/5 | 3 | 1 | 0 |
| 52 | `api/gateway/src/index.ts:679-740` | 12/25 | 4 | 9 | 0 |
| 31 | `session/session-format-v3-to-v4/src/relationships.ts:85-200` | 29/100 | 16 | 55 | 0 |
| 34 | `core/session/src/fork.ts:21-30`, `core/session/src/repair.ts:53-200` | 24/41 | 15 | 2 | 0 |
| 35 | `client/ui-chat/src/client/conversation-nodes/tool.ts`, `client/ui-conversation/src/client/conversation/location-index.ts` | 73/469 | 187 | 199 | 0 |
| 40 | `jobs/jobs-local/src/ring.ts:25-112` | 25/46 | 9 | 12 | 0 |
| 41 windows / redelivery | `client/ui-conversation/src/client/conversation/assembler.ts:251-380` | 6/70 | 38 | 26 | 0 |
| 21 restores | `core/session/src/repair.ts:53-200` | 12/35 | 11 | 12 | 0 |
| 21 targets | same range | 11/35 | 12 | 12 | 0 |
| 23 decisions | same range | 11/35 | 9 | 15 | 0 |
| 22 | `api/workspace-files/src/index.ts:296-319` | 3/17 | 2 | 12 | 0 |
| 48 | `client/ui-deliverables/src/present-open.ts:70-127` | 14/32 | 16 | 2 | 0 |
| 24 routes | `client/connection/src/rpc-host.ts` | 18/91 | 12 | 53 | 0 |
| 49 contract | `core/tools/src/pipeline.ts:185-235`, `core/tools/src/index.ts:162-298` | 15/49 | 10 | 23 | 0 |
| 49 lineage | `core/tools/src/pipeline.ts:117-165` | 4/17 | 10 | 3 | 0 |
| 49 fixed view | `core/tools/src/index.ts:282-298, 393-401` | 4/9 | 3 | 2 | 0 |
| 26 | `core/tools/src/pipeline.ts:117-235, 300-345` | 13/36 | 14 | 8 | 0 |
| 37 | same ranges | 14/36 | 14 | 8 | 0 |
| 24 policy | `experimental/liveshare/src/host/viewer-access-policy.ts:298-557` | 1/27 | 5 | 19 | 0 |
| 25 version | `api/session-controller/src/media-references.ts:25-60` (fixed `254a15c`) | 10/26 | 12 | 4 | 0 |
| 25 jobs | `viewer-access-policy.ts:132-180, 470-557` | 0/7 | 3 | 2 | 0 |

Unit 17 also has two mutants whose reach smh could not decide (`pipeline.ts:222-223`, the final dispatch decision after the guards); reading them, the fixture's single call has no guards, so the changed condition decides the same way.

### Why each undetected change survives

- **Unit 9, lines 530–535.** They validate the arguments of a stream open. The fixture always sends a valid empty argument object.
- **Unit 9, line 618.** It asserts the forwarded event name. The fixture forwards only `approval/request`.
- **Unit 9, lines 571, 681, 708, 712, 714, 730 and 731.** They remove a closed client, keep per-client delivery bookkeeping, end a closed queue or release listeners and contexts. A later delivery to a closed client is never read, so no checkpoint changes.
- **Unit 9, line 667.** It registers abort listeners as one-shot. Nothing aborts.
- **Unit 9, line 692.** It ignores a result for an event delivered to a superseded client. The fixture only answers cards from its current connection.
- **Unit 9, not reached.** A failed context effect (640), a forwarding error (675), `rejected` and empty outcomes (699–702), cancellation (724–725) and closing all events (743) do not occur; the fixture answers with results only.
- **Unit 13, lines 396, 405 and 412.** They cache the scan of the acceptance history. Without the cache the history is rescanned with the same result.
- **Unit 13, line 401.** The changed condition skips only `user/message` events. The fixture records queued insertions and never executes a turn, so the log has none.
- **Unit 13, line 409.** Every message in the fixture has a `user` source with an `rpcId`, so the source-kind conditions decide the same way.
- **Unit 13, line 377.** The fixture's upload binding has an empty `commit`.
- **Unit 13, line 350.** The acceptance check at the start of admission never returns here: earlier acceptance is found either before (325) or after (365) content preparation.
- **Unit 13, not reached.** Empty-content continuation (330–339), image modality (353–355) and errors thrown after preparation (379–384) do not occur; an invalid attachment is rejected before admission starts.
- **Unit 14, `bug-steer-from-next-step`.** Only the target is ever steered, so `next-step` holds just that message; moving it to the end leaves the list unchanged. The patch changes only the receipt of a repeated steer (Q14a), which the judge leaves open.
- **Unit 14, inbox lines 109–110, 172 and 196–214.** They change the `discardRemoved` flag or the normalisation of splice arguments. The fixture claims from position 0 with in-range counts and never records a removal, so every normalisation decides the same way. Lines 179–180 locate an identity that is not pending, which the claim fixture never asks for.
- **Unit 14, commands lines 471–482, 508 and 518.** They validate edit content, restore a cold Agent or retire upload receipts. The fixture edits with plain text on a live Agent without uploads. Line 507 distinguishes a user source, which every queued message has. Inbox lines 141–155 return `false` or `true` for a message that is or is not pending; the controller looks the message up first, so these returns are not read.
- **Unit 15, `bug-retired-stream-decides`.** The HTTP entry already refuses a result naming a retired stream (`gateway/src/index.ts:485`), and deleting that refusal also survives because the delivery check at line 692 refuses it. Either check alone suffices at this entry point.
- **Unit 15, lines 476–477 and 480.** The fixture's peer is a live owner with interactions. The remaining survivors repeat unit 9's: argument validation, cleanup and unanswered outcome kinds.
- **Unit 17, `bug-no-entry-abort-check`.** The fixture's call has entered preparation before any `stop`, so the entry check never sees an aborted signal.
- **Unit 17, `bug-stopped-body-reports-success`.** The surrounding execution wrapper also turns a body that finished after cancellation into `ABORTED`; either conversion alone suffices. The judge leaves a body that ignores cancellation unconstrained, as the rule file says.
- **Unit 17, lines 206–208, 272–291.** They concern a policy rejection's identity, the wrapper's signal fusion and listener disposal. The fixture's policy always allows and its wrapper does not replace the signal.
- **Unit 18, lines 122–143.** Config validation, the projection's state version and duplicate-event deduplication; the fixture uses one valid policy and records each event once.
- **Unit 18, lines 161, 197, 225–235.** Always-mode fields, the projection-ready and lifetime checks, and provider `Retry-After` handling; the fixture uses normal mode without a provider delay. Lines 204–210 and 228–232 are the always-mode and `Retry-After` branches themselves.
- **Unit 19, `bug-last-terminal-wins`.** The fixture's producer outcome is a promise that resolves once, and a kill of a settled job returns before settling, so `settle` runs once per job.
- **Unit 19, lines 341, 489–495, 562–566, 626–653.** Offset validation, one-time result delivery, the settled-append warning, kill-reason merging, exit codes, the `finishedAt` stamp and the settled retention trim. The observed rows contain status and output text only, and the retained output is far below every cap. Lines 342 and 627–631 are not reached: no read uses an invalid offset and no kill carries a reason.
- **Unit 20 frames, `bug-success-not-retained`.** The JSDoc says when transient rows retire, and the judge checks only that none retires early; it does not require a successful attempt to retire at its step end. The model detects the change. Unit 20 frames also has six mutants of reach unknown at `assistant-stream.ts:158`, the arithmetic of a rebaseline's expected index; reading it, every rebaseline in the domain is caused by a skipped index whose size these mutants do not change.
- **Unit 20 journal, lines 321–342.** A partially overlapping entry (322) and a superseded repair (336) do not occur; the publish order of `firstCursor` and the resume cursor (340–342) only matters after a reconnect.
- **Unit 20 frames, lines 111–216.** Bookkeeping of published sequence numbers, the pending settlement map and settlement identity checks; the fixture settles one attempt with one sequence number. Lines 132–140 and 178 handle frames for another revision and a stale index, which the fixture does not send.
- **Unit 23, `bug-retired-stream-decides`.** As in unit 15, the HTTP entry already refuses a reply naming a retired stream (line 485).
- **Unit 23, `bug-any-peer-answers`.** The fixture has one owner Peer, so no reply comes from another Peer; unit 24's peer fixture covers that case.
- **Unit 23, other survivors.** The same peer, argument and outcome-kind checks as units 9 and 15.
- **Unit 24 interaction.** The viewer's probe carries no event result, so it is refused whether the owner check (479) or the argument parse refuses it; only the error code changes, which the judge does not constrain and the model observes. That fixture has one owner Peer with interactions, so the Peer and interaction checks are not exercised; the peer fixture exercises both.
- **Unit 24 peer, `bug-viewer-may-answer`.** The peer fixture has owner Peers only.
- **Unit 28, `bug-first-message-wins` and the output-selection mutants.** Each fixture child has one non-empty assistant message, so first, last and streamed fallback agree. Lines 145 and 163 (reach unknown) are default parameters and the structured-result branch, which the fixture never uses.
- **Unit 29, `bug-dispatch-ignores-wrapper-abort`.** Both bodies have started before any stop, so the pre-dispatch check is never the deciding one.
- **Unit 29, `bug-stopped-body-reports-success`.** The pipeline's completion stage also turns a body finishing after cancellation into `ABORTED`. The remaining survivors repeat unit 17's preparation and wrapper checks.
- **Unit 39, `bug-commit-before-decode`.** It advances the committed byte count before a row decodes. The framing fixture has no undecodable rows, and the physical fixture observes event counts, not bytes. Each fixture reaches only some patches: framing never writes a malformed row, physical feeds whole lines.
- **Unit 39, source.** Fragment buffering arithmetic (429–441), the finished flag (466–468) and the line counter (479) do not change the observed counts; the structural-admission and turn-end branches (485–516) need a damaged row followed by a turn end, which only the physical fixture's last case has.
- **Unit 42, `bug-unknown-error-continuable`.** Which errors qualify is open (Q42a), so the judge accepts either answer; the model detects the change. The source mutant at line 28 (reach unknown) changes the projection's state version, which this fold never reads.
- **Unit 44, crashed patches.** Without the array brackets or the diagnostic reservation, the ledger's own invariants fail and the fixture throws. The surviving source mutants change the image-entry branch (21), the empty-prefix push (31) and the success path with a completion value (41–43); the fixture has text entries only and no completion value.
- **Unit 45, source.** Line 314's error-code test and 319's result fields concern errors other than `FS_TOO_LARGE` and the `offset`/`eof` fields, which the fixture does not observe; the byte-window branch (309, 317) and the local provider's size probe for special files (fs-local 212–213) are not reached.
- **Unit 47, source.** Lines 118–119 map helper errors that carry a shared filesystem code; the fixture's only failure is a lost transport.
- **Unit 52, `bug-sender-only-delivery`.** The fixture has one client, so the sender's delivery is the only one. Other survivors repeat unit 9's.
- **Unit 31, source.** The validator also checks other event types, preserved inherited prefixes, repairs of unstarted calls and argument consistency (lines 85–200); the fixture builds one step with one declaration message, `tool/call` events and results.
- **Unit 34, source.** The closer also restores claimed input and cancels approvals; the fork fixture has neither. Two mutants change the time stamps of synthetic events, which are not observed.
- **Unit 35, source.** The two files contain the whole tool card and Turn/Step index; the fixture renders cards from complete, durable results only, so live chunks, inspection, focus and the summary text are not exercised (199 not reached). Most reached survivors change fields the observation omits, such as activity summaries and detail rows. Ten reach-unknown mutants are module constants and type guards.
- **Unit 40, source.** The ring's channel labels, gap markers and UTF-8 boundary trimming of an oversized single chunk (lines 25–35, 82–90) are reached only with chunks larger than the cap or with channels, which the fixture does not use.
- **Unit 41, `bug-append-duplicates`.** The fixture redelivers only older pages; live entries arrive once, so the append de-duplication is never needed. The assembler range also covers Turn/Step locations, transient settlement and Context replay, which a message-only window does not reach.
- **Units 21 and 23, source.** The cold-repair fixtures end each log at a crash point and compare the closing events. Deleting the bookkeeping of the open step (62–69), the last event (117) or the pending-call reset at a turn end (122) leaves the same closers for these logs, because every log ends inside the turn and step it opened last. The sequence arithmetic (89, 159) shifts numbers that the observation reports relative to the log's end. Unit 23's decision logs never close a step by themselves, so 69–94 are not reached there. Lines 126–172 track calls appended to a message surface and synthetic results for started calls; the fixtures' calls are approvals still waiting, not appended `tool-call` blocks.
- **Unit 22, source.** The fixture reads complete small files, so the byte-window `eof` arithmetic (309) and the `FS_TOO_LARGE` mapping (314–317) are not reached; line 319's `offset` and `eof` fields are not observed.
- **Unit 48, source.** Abort checks (77, 93, 118, 124) never fire without an abort. The remaining reached survivors change the HTTP status number of a refusal or the boolean structure of a validity test whose operands all agree in the fixture, such as a request that names a valid action, Session and index at once. The judge checks which requests open a file, not refusal status codes.
- **Unit 24 routes, source.** The routes fixture sends viewer and owner Fetch requests through one shared `/api` handler. Reached survivors are the Peer disposal effect (79–86), Fetch route registration checks (174, 296–299) and route-declaration validation (338), which only throw on malformed routes. The 53 not-reached mutants are RPC dispatch, upgrade handling and endpoint parsing for channels the fixture never opens; the 8 reach-unknown ones are module-level patterns (30–31).
- **Unit 49, `bug-last-guard-wins` and `bug-own-not-exempt`.** Unit 49 combines units 1, 2 and 37. The contract fixture registers one guard and no scope layer of the Agent's own, so the first and last denial coincide and no own-layer exemption is needed. Unit 1 kills the first patch and unit 2 the second.
- **Unit 49, `bug-snapshot-by-name`.** It survives in all three fixtures because none replaces a registration after `resolve`. K4 fixes a definition per name within the step; invalidation by same-name replacement is unit 2's V9, and unit 2 kills it.
- **Unit 49 contract, source.** `restrict()` argument validation and its errors (165–182), conditional activation (266–278) and snapshot disposal (281–291) belong to unit 2's rules; the fixture neither restricts nor deactivates tools. The reached survivors on pipeline lines 206–208 change `approvalCancelled`, which only matters after the caller cancels during approval. Lines 212–216 keep registrations for names the view then does not use.
- **Unit 49 lineage, source.** Agent, tool set, schema and finalizer fields (128–164) are not observed by the lineage fixture, which records only the parent token and root identity. The deferred-context and argument-serialisation branches (142–156) are not reached.
- **Unit 49 fixed view, source.** `dispose` and the closed check (283, 286) matter only after the tool set is disposed, which the fixture does at the end; line 290 has the same cause as `bug-snapshot-by-name`. Guard-result normalisation (397) is not reached because the fixed-view fixture has no guards.
- **Unit 26, `bug-denial-skips-post` and `bug-policy-denial-runs-guards`.** Unit 26's rule I2 asks that a guard denial still ends with a result event; the `--visits` run denies at the guard and leaves out the `post` stage, so neither the post-execute hook nor a policy denial is in its rules. Unit 37's run denies at the policy and observes `post`, and kills both.
- **Units 26 and 37, source.** Both runs share the call-visits fixture, so the same 22 mutants survive. The parent and schema fields (139–140) and the rejection check for child calls (128) need a parent call or schema, which the fixture never supplies; unit 49's lineage run covers the parent. Finalizer and content-projector bookkeeping (152–164, 318) and the cancellation flags (206–208, 329, 342–343) only change results after a cancellation, and nothing cancels. Lines 142–156 and 180 are deferred contexts, concluding executions, non-serialisable arguments and the preparation finalizer of a rejected call, none of which occur. Unit 26's reach-unknown mutant at 223 changes whether a denial carries `info`, which the fixture's string denial never has.
- **Units 24 policy and 25 jobs, patches.** Which actions a viewer may call is data: the endpoint classification table and each role's action list, which a load-time assertion keeps equal. A patch that edits only one side fails that assertion, so each patch moves an action in both places. smh does not mutate string literals, so the generated mutants never touch this data and the hand-written patches carry the check.
- **Units 24 policy and 25 jobs, source.** The fixture's share has one Session, no forks, no Workspaces and no exposed plugin methods. The child filter (480), exposed endpoints (540), Workspace bindings (528–529) and the fork and child-write refusals (337–437, 512, 521) therefore decide nothing, and refusal explanations (456–458) are not observed. Line 299 is not reached because no binding in the fixture carries a condition that is evaluated.
- **Unit 25 version, source.** The original's version is mtime-based and changes from run to run, so this run mutates the fixed checkout `254a15c` and its patches are written against it. Survivors change the status number or the structure of refusals for a missing or relative path, a non-file, an oversized file and an unknown MIME type (29–52); the fixture requests one existing small text file and observes the redirect and the served bytes. Filesystem error mapping (56–60) is not reached.

## Units 10–12, 16, 27, 30, 32, 33, 36, 38, 43, 46, 50, 51: real Host suites

Measured with smh `a1f8d71` on 2026-12-01 and 2026-12-02. These units have no component entry: their observation comes from a Vitest suite that drives the real Host, its worker processes and, where a rule concerns the Web, Chrome. The suite records smh cases and serves as the live implementation through `e2e-implementation.py`, so `smh mutate` reruns the whole suite against each mutant. [Component driver](../evidence/shared/mutate-component.py) · [Rebuild step](../evidence/shared/rebuild-packages.py) · [Suite as an smh subject](../evidence/shared/e2e-implementation.py)

The trial stages the pinned sources with `git archive`, as for the component comparisons, together with the applications, the native packages, the snapshot fixtures and the root and Web Vitest configurations. Built `lib` outputs are copied, not linked: a Host process started from a linked `apps/cli/lib` resolves its imports from the original Host's real paths and would never load a mutant. Native binaries and the client build record, which are built outside `lib`, are linked; only the static Web bundle stays linked to the original. Before each run, every package a patch or mutant touches is rebuilt in the stage: TypeScript emits the package (its Host and client halves separately when it has both), then tsdown bundles every entry the package's own configuration names, such as `pipeline`, `run-code` and the runtime workers, with the workspace build's defaults and decorator plugin. A comment-only control patch on `repair.ts` reproduces unit 33's recording exactly; a real patch there changes it.

Unit 32 mutates the fixed checkout `254a15c`: its rules hinge on the admission of a batch that repeats a call ID, which the original lacks (issue 1), and its patches change that fix. The other units mutate the original `2e39e70`; where it reproduces a recorded finding (units 30, 33, 36, 38), the original's report is the baseline and only a mutant's further changes count.

| Unit | Patch | Model | Judge | Both |
| --- | --- | --- | --- | --- |
| 10 | `bug-denial-executes` | killed | killed | killed |
| 10 | `bug-stop-not-forwarded` | killed | killed | killed |
| 10 | `bug-top-level-unreviewed` | killed | killed | killed |
| 11 | `bug-late-allow-dispatches` | killed | killed | killed |
| 11 | `bug-unload-keeps-auto` | killed | killed | killed |
| 12 | `bug-dispose-as-user-cancel` | killed | killed | killed |
| 12 | `bug-missing-tool-generic-error` | killed | killed | killed |
| 16 | `bug-error-finish-accepted` | survived | survived | survived |
| 16 | `bug-failure-asks-user` | killed | killed | killed |
| 16 | `bug-high-risk-allow-accepted` | killed | killed | killed |
| 16 | `bug-never-asks-user` | killed | killed | killed |
| 27 | `bug-child-id-from-root` | killed | killed | killed |
| 27 | `bug-parent-token-dropped` | killed | killed | killed |
| 27 | `bug-root-is-parent` | killed | killed | killed |
| 27 | `bug-start-parent-is-root` | killed | killed | killed |
| 30 | `bug-cancelled-body-succeeds` | survived | survived | survived |
| 30 | `bug-notice-drops-output` | killed | killed | killed |
| 30 | `bug-notice-reports-completed` | killed | killed | killed |
| 32 | `bug-duplicate-attempt-unsettled` | survived | killed | killed |
| 32 | `bug-duplicate-batch-admitted` | killed | killed | killed |
| 32 | `bug-duplicate-message-logged` | killed | killed | killed |
| 33 | `bug-recovery-reports-success` | killed | killed | killed |
| 33 | `bug-recovery-result-unlinked` | killed | killed | killed |
| 33 | `bug-started-call-not-started` | killed | killed | killed |
| 36 | `bug-recovery-reports-success` | killed | killed | killed |
| 36 | `bug-recovery-result-unlinked` | killed | killed | killed |
| 36 | `bug-started-call-not-started` | killed | killed | killed |
| 38 | `bug-kill-cause-lost` | killed | killed | killed |
| 38 | `bug-settle-before-terminal-check` | survived | survived | survived |
| 38 | `bug-settlement-not-recorded` | killed | killed | killed |
| 43 | `bug-body-misses-cancel` | survived | survived | survived |
| 43 | `bug-cancelled-body-succeeds` | survived | survived | survived |
| 46 | `bug-history-ignores-queue` | survived | survived | survived |
| 46 | `bug-history-never-refreshed` | killed | killed | killed |
| 46 | `bug-invalid-files-dropped` | survived | survived | survived |
| 46 | `bug-no-early-acceptance-check` | survived | survived | survived |
| 46 | `bug-no-recheck-after-preparation` | survived | survived | survived |
| 50 | `bug-worker-unconfined` | killed | killed | killed |
| 50 | `bug-workspace-write-unconfined` | killed | killed | killed |
| 51 | `bug-bytes-counted-as-characters` | killed | killed | killed |
| 51 | `bug-bytes-never-released` | killed | killed | killed |
| 51 | `bug-call-limit-off-by-one` | killed | killed | killed |

| Unit | Production ranges | Detected / valid | Reached, no difference | Not reached | Reach unknown | Invalid |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 10 | `experimental/auto-review/src/index.ts:700-780` | 15/26 | 10 | 0 | 1 | 0 |
| 11 | `experimental/auto-review/src/index.ts:741-802` | 18/31 | 12 | 0 | 1 | 0 |
| 12 | `core/tools/src/pipeline.ts:263-292`, `core/agent-loop/src/index.ts:494-530` | 5/19 | 10 | 4 | 0 | 0 |
| 16 | `experimental/auto-review/src/index.ts:614-668, 700-780` | 50/82 | 16 | 16 | 0 | 0 |
| 27 | `core/tool-executor-ptc/src/ptc.ts:470-560` | 8/14 | 2 | 4 | 0 | 0 |
| 30 | `core/tools/src/pipeline.ts:263-292`, `subagent/subagent/src/continuation-messages.ts:141-176` | 7/20 | 8 | 2 | 3 | 0 |
| 32 | `core/tools/src/executor.ts:50-64`, `core/agent-loop/src/agent.ts:646-656` (fixed `254a15c`) | 6/6 | 0 | 0 | 0 | 0 |
| 33 | `core/session/src/repair.ts:53-200` | 23/35 | 12 | 0 | 0 | 0 |
| 36 | same range | 23/35 | 12 | 0 | 0 | 0 |
| 38 | `jobs/jobs-local/src/index.ts:500-512, 619-645` | 3/17 | 14 | 0 | 0 | 0 |
| 43 | `core/tools/src/pipeline.ts:263-292` | 2/10 | 6 | 2 | 0 | 0 |
| 46 | `api/session-controller/src/commands.ts:323-416`, `core/session/src/repair.ts:53-200` | 37/82 | 24 | 21 | 0 | 2 |
| 50 | `ptc-runtime/ptc-runtime-node/src/worker.ts:300-320` | 5/13 | 8 | 0 | 0 | 0 |
| 51 | `ptc-runtime/ptc-runtime-node/src/worker.ts:300-320, 365-390` | 23/34 | 10 | 1 | 0 | 0 |

### Why each undetected change survives

- **Unit 16, `bug-error-finish-accepted`.** It lets a reviewer stream that ends in `error` pass the first check; the next check, `kind !== 'stop'`, still throws, so the review still fails. The patch is equivalent.
- **Units 10, 11 and 16, Auto review hook.** The fixture's calls all have an Agent and none is `run_code` (743); no call arrives after shutdown starts (749); the review drain bookkeeping (754, 778, 779) matters only for a review in flight at shutdown; deleting the shown-schema cache (760) makes the next review re-send schemas, which the trace does not record. The reviewer's reason text in a denial's `info` and the ask prompt (703, 716) is not observed; line 703 is reach unknown. Unit 10's reviews never fail (764) and no Session pins `never` (770). Unit 11's reviews all allow, so the deny-and-`never` branch (770) decides nothing and an allowing review returns the downstream decision either way (775); its listener order (781, reach unknown) matters only against another pre-execute listener, which the fixture has none of; after unload the listener itself is disposed, so the `accepting` flag (788) is never read again.
- **Unit 16, reviewer protocol parser.** The fixture's reviewer outputs are always JSON objects (616), and every denial carries a reason, so the two-member denial branch (629) decides nothing new; a stream ending in `error` or `aborted` still throws at the next check with a message that names the ending (651); the reviewers emit one text block and no reasoning, so the reasoning check (663) inspects an empty slice. The non-object, repeated-member and malformed-protocol throws (617, 622, 632–636, 653, 656, 664) are not reached.
- **Unit 12, Agent disposal.** The fixture disposes an Agent that is ready and has an empty inbox, so waiting for the machine (511) and keeping the inbox (515) decide nothing, and the listener removal (499) is not observed; no disposal step fails (517, 523, 528, not reached).
- **Units 12, 30 and 43, tool body dispatch (`pipeline.ts:263-292`); patches `bug-cancelled-body-succeeds` (30, 43) and `bug-body-misses-cancel` (43).** Two layers convert cancellation: the dispatch converts a body that returns after cancellation, and the post stage (lines 329 and 377) converts any non-error result whose caller was cancelled, choosing the code by `bodyInvoked`. Removing either layer, or its `bodyInvoked` mark, leaves the other to produce the same `ABORTED`. No fixture installs an around-wrapper, so the wrapper's signal is the caller's: passing it to the body (275, 291, `bug-body-misses-cancel`) changes nothing. The signal fusion's disposal (272, 290) is listener cleanup; no body throws, so the error branch (286) is not reached in 30 and 43.
- **Unit 30, settlement notice.** Lines 145–146 are default parameters (reach unknown); each child's closing text is non-empty, so the empty-text filter (153) decides nothing; the structured-result branch (163, reach unknown) is unused.
- **Unit 27, PTC sub-call scheduling.** The fixture's sub-call count stays well below the limit, so `>` and `>=` agree (472) and the limit error (474–475) is not reached; no sub-call fails, so the error result's `isError` (505) is not read; the log work set (535) and the run-over rejection (544) concern calls after the run ends, which do not occur.
- **Units 33 and 36, cold repair.** Every fixture crash leaves the open step's calls unanswered and the step itself open. Resetting the open step at turn and step boundaries (62, 66, 72) and clearing pending calls at a boundary (122) only matter for a log that closed a step before the crash; removing an answered call from the pending set (139–141) only matters for a call answered within the open step, which the fixtures do not have.
- **Unit 38, `bug-settle-before-terminal-check`.** It lets a second settlement overwrite a terminal job unless that job failed. The only other settlement path, a teardown whose cancel throws, settles `failed`, which the mutated guard still stops, so no job is settled twice. The patch is equivalent.
- **Unit 38, source.** The kill reason, detail, exit code and result fields (506, 626–639) and the `stopping` event (508) are not observed; the retained output (645) is far below the ring's cap.
- **Units 50 and 51, worker launch.** `packaged` (301) only moves the heap flag between the arguments and `NODE_OPTIONS` and sets a marker variable; the fixture's programs are far below the heap limit. The environment filter (310) decides which inherited variables are unset in the worker, and the programs read none of them. The handle field (317) is read only at disposal; the subprocess provider always supplies the control and output pipes (318); output is ASCII, so the encoding call (320) changes nothing.
- **Unit 51, binding calls.** The fixture's calls arrive while a program is evaluating (365), every binding object exists and the programs call only declared names (368, 369), so these conditions decide the same way; no binding throws, so the rethrow (384) is not reached.
- **Unit 32, `bug-duplicate-attempt-unsettled`.** It ends the rejected Turn without recording the streamed attempt. The attempt audit appears only in the per-Turn projection, which carries Host sequence numbers and is therefore not among the fields compared with the model; the judge reads it (K4) and rejects the change. All six generated mutants of the duplicate-ID admission are detected.
- **Unit 46, patches shared with unit 13.** Unit 46 resubmits one text prompt with its request ID after a disconnect, a stop and each restart; by then the prompt's `user/message` is recorded, so an acceptance history that ignores queued insertions (`bug-history-ignores-queue`) still finds it. The prompt has no file parts (`bug-invalid-files-dropped`), and nothing resubmits it while its content is being prepared (`bug-no-recheck-after-preparation`). Skipping the early acceptance check (`bug-no-early-acceptance-check`) leaves the check after preparation to answer the repeat, as in unit 13. `bug-history-never-refreshed` is killed: the restarted Host must rebuild the history to recognise the request.
- **Unit 46, source.** Repeats return at the acceptance check at the start of admission, so the later `accepted` constants (350, 365) are on branches the fixture does not take. The prompt is queued on an idle Session, where steering it instead (375) starts the same turn; it has no uploads to commit (377). The receipt cache (395–412) is rebuilt from the same log with the same result, and no forked prefix is skipped (407). Marking text as an image (347) only feeds the model-modality test (353–355), which the fixture's route never reaches; empty-content continuation (330–339) and errors after preparation (379–384) are not reached. The `repair.ts` survivors repeat units 33 and 36. Two statement deletions (356, 368) do not compile and are invalid.
