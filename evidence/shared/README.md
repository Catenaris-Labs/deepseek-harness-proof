# evidence/shared

Shared drivers, fixtures and checks. [`../../check.sh`](../../check.sh) runs the top-level checks in order. Each unit's own suites live in `evidence/<topic>/<unit>/` and are described in its report under [`docs/history/`](../../docs/history/README.md).

## Baseline (in [`evidence/baseline/`](../baseline/))

| File | Role |
|---|---|
| [fixes.series](../baseline/fixes.series) | The nine fix patches that turn upstream `2e39e70` into the patched baseline, in order |
| [apply-fixes.sh](../baseline/apply-fixes.sh) | Applies the series; `--check` confirms `upstream/` equals `2e39e70` plus the series |

## Top-level checks (run by `check.sh`)

| File | Role |
|---|---|
| [check-lean-models.py](check-lean-models.py) | Builds every Lean project, audits theorem axioms, rejects definitionally trivial function contracts and cross-domain identifiers |
| [check-session-coverage.py](check-session-coverage.py) | Classifies every refinement against the shared session model, enforces companion theorems and two consumers per shared protocol, and checks the generated table in `docs/LEAN-MODEL-COVERAGE.md` (`--write` regenerates it) |
| [check-properties.py](check-properties.py) | Checks the property registry `spec/properties.json` against the Lean sources, evidence and findings, and checks the generated `docs/PROPERTIES.md` (`--write` regenerates it) |
| [check-recorded-cases.py](check-recorded-cases.py) | Builds temporary original and patched Hosts, records the eight suites on both, replays them against the Lean model, runs the runtime certificates and the crash-prefix sweep |
| [check-kernel-recordings.py](check-kernel-recordings.py) | Finite-domain kernel certificates for units 1, 7 and 8, including negative controls |
| [check-component-diffs.sh](check-component-diffs.sh) | Runs the Lean-versus-TypeScript component comparisons |

## Certificates

| File | Role |
|---|---|
| [lean_terms.py](lean_terms.py) | Validating encoders from probe JSON to Lean terms, shared by the certificate generators |
| [gate_certificate.py](gate_certificate.py) · [Unit1Certificate.lean](Unit1Certificate.lean) | Unit 1: compiles 21,000 real gate observations into an exhaustive Lean decision tree |
| [runtime_certificates.py](runtime_certificates.py) · [certificates/](certificates/) | Units 5, 21, 23, 25 and 31: per-baseline certificates from fresh production observations, with Lean templates |
| [record-batch.mjs](record-batch.mjs) · [record-approval-audit.mjs](record-approval-audit.mjs) · [record-file-versions.mjs](record-file-versions.mjs) | Probes staged into each baseline for the runtime certificates |

## Recordings and crash consistency

| File | Role |
|---|---|
| [system-stop.e2e.ts](system-stop.e2e.ts) | 60 stop, answer, deny and finish schedules in the real Web Host; also the detached-job lifetime and the session logs for the sweep |
| [await-interleavings.e2e.ts](await-interleavings.e2e.ts) | 60 schedules that pause a prompt at each real `await` between its claim and `user/message`, or inside admission, while other requests complete; issue 10 |
| [steer-recovery/](steer-recovery/) | Issue 8: steering across a torn JSONL batch, the zstd byte scan, SQLite and claim controls |
| [crash-prefix-sweep.ts](crash-prefix-sweep.ts) | Cold-opens every record prefix and partial repair of the dumped Host logs with the baseline's own repair, with per-baseline expected violations |
| [record-inbox-recovery.mjs](record-inbox-recovery.mjs) · [record-session-cut.mjs](record-session-cut.mjs) | Production inbox and cold-repair recordings for the recovery and session-cut suites |

## Component comparisons

| File | Role |
|---|---|
| [compare-predictions.mjs](compare-predictions.mjs) | Shared harness: computes Lean predictions before running the production subject |
| [compare-call-visits.mjs](compare-call-visits.mjs) | Native call preparation, dispatch and visit identity |
| [compare-cold-repair.mjs](compare-cold-repair.mjs) | The production log closer and its synthetic source edges |
| [compare-delivery.mjs](compare-delivery.mjs) | File delivery across independent filesystem scopes and desktop handoff |
| [compare-session-files.mjs](compare-session-files.mjs) | Workspace reads and the session media route under file replacement (real SHA-256) |
| [compare-descriptors.mjs](compare-descriptors.mjs) | Path lookup, open-descriptor identity and TCP bytes over 720 permutations |
| [compare-process-io.py](compare-process-io.py) | Bounded reads over loopback TCP while an open file is replaced |
| [compare-viewer-policy.mjs](compare-viewer-policy.mjs) | Host viewer-policy decisions for session media, without remote requests |

## Fixtures shared by unit suites

| File | Used by |
|---|---|
| [web-host.ts](web-host.ts) | Real Web Host process launcher for the crash, restart and delivery suites (units 21–23, 32–36, 38–40, 42, 46 and issue 8) |
| [approval-gateway.mjs](approval-gateway.mjs) | Approval gateway for units 15, 23 and 52 |
| [seeded-delivery.ts](seeded-delivery.ts) | Seeded delivery sessions for units 45 and 47 |
| [paged-cards.ts](paged-cards.ts) | Paged history fixtures for unit 35 |
| [step-crash.ts](step-crash.ts) | Interrupted-step fixture for unit 33 |
| [unknown-result-provider.ts](unknown-result-provider.ts) | Model provider for torn and unknown results in units 39 and 46 |
| [review-traces.e2e.ts](review-traces.e2e.ts) · [run-review-traces.sh](run-review-traces.sh) | Review trace collection in the real Web fixture |
