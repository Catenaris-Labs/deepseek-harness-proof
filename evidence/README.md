# evidence

How the Lean model was compared with the real DeepSeek Harness implementation.

| Path | Contents |
|---|---|
| [`baseline/`](baseline/) | The [original reference revision](baseline/original.rev). The [harness submodule](../upstream) pins the repaired Host |
| [`shared/`](shared/README.md) | Drivers, fixtures and top-level checks shared across units, indexed in its README |
| `<topic>/<unit>/` | One unit's checks: smh configuration (`smh.json`, `domain*.json`, `probe.ts`), Web Host and browser tests (`*.e2e.ts`, `run.sh`), component comparisons (`compare-*.mjs`), triage and reviewed baselines, mutation patches (`bugs/`) and fix patches (`fix-*.diff`) |

The Lean executables these checks call are built from `../lean/properties/<topic>/<unit>/`. What each unit found is in its report under [`../docs/history/`](../docs/history/README.md).
