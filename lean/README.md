# lean

The semantic model and the proofs. Every Lean source separates the two: model files hold types and executable definitions, proof files hold theorems and refinements, and a proof file imports its model file but never the reverse.

| Path | Contents |
|---|---|
| [`model/`](model/) | The shared semantic model every unit builds on. `Model/<X>.lean` holds definitions; `Model/Proofs/<X>.lean` holds the theorems and refinements about them; `Model.lean` imports both; `Replay.lean` is the `model-replay` executable that `evidence/` uses to replay recorded traces. |
| [`properties/<topic>/<unit>/`](properties/) | One Lean package per unit. `UnitN/Model.lean` is the unit's own model (often a local abstraction refined into the shared model), `UnitN/Proofs.lean` its theorems and refinements, `UnitN.lean` imports both, and `Replay.lean` builds the executable (`unitN-judge` or `unitN-semantics`) that the unit's implementation checks call. |
| [`smh/`](smh/) | The vendored smh protocol, machine and refinement library, compared byte for byte with the revision in [`../smh.rev`](../smh.rev). |

Each unit is a separate Lake package because smh's `model status` treats every package that imports the shared model as one unit. Build one with `lake build` inside its folder; `../evidence/shared/check-lean-models.py` builds all of them and audits their axioms.

To see which theorem proves which property, use [`../docs/PROPERTIES.md`](../docs/PROPERTIES.md).
