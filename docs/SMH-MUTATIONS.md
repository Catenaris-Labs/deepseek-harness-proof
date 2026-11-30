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
