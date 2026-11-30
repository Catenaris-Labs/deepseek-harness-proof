# spec

Numbered rules with their sources. The project built its first Lean models from the code and later organised the documentation into specifications.

- `spec/<topic>/<unit>.md` holds the numbered rules (R1, R2, …) that a unit took from the official DeepSeek Harness documentation, each with its source. 24 units have such a file; the other units state their rules in their report under [`docs/history/`](../docs/history/README.md).
- [`properties.json`](properties.json) is the property registry. Each entry names one property, the unit (or the shared model) it belongs to, its rules, the Lean theorems that prove it, the original-baseline counterexample theorems when the implementation violates it, the implementation evidence, and the result. [`evidence/shared/check-properties.py`](../evidence/shared/check-properties.py) checks every reference and generates the traceability table [`docs/PROPERTIES.md`](../docs/PROPERTIES.md).

Topics: `gate` (tool-call gate, visibility, call identity), `isolation` (sandbox, sessions, network, PTC limits), `approval`, `turns` (submission, queues, stops, retries), `recovery` (crash recovery, tool results, background jobs), `agents` (child agents, same-turn calls), `ui` (tool cards, pagination), `delivery` (file delivery).
