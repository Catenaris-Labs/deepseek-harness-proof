"""Compile real gate observations into a shared decision tree with exhaustive Lean patterns."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
AXES = ("abort", "pre", "tool", "approval", "agent", "guards", "wrapper")


def pattern(axis, value):
    if axis == "guards":
        if not isinstance(value, list) or len(value) > 3 or any(type(b) is not bool for b in value):
            raise ValueError((axis, value))
        ctor = ("empty", "one", "two", "three")[len(value)]
        return "." + ctor + "".join(" true" if b else " false" for b in value)
    if axis == "approval":
        value = {None: "absent", "allowed-once": "allowed"}.get(value, value)
    if axis == "agent" and type(value) is bool:
        return str(value).lower()
    if not isinstance(value, str) or not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9]*", value):
        raise ValueError((axis, value))
    return "." + value


def make_proof(rows):
    source = [(ROOT / "evidence/shared/Unit1Certificate.lean").read_text(),
              "namespace GateCertificate", "open Unit1",
              "set_option maxHeartbeats 5000000", "set_option maxRecDepth 8192"]
    tree = {}
    nodes = {}
    for case, out in rows:
        path = [pattern(axis, case["hasAgent" if axis == "agent" else axis]) for axis in AXES]
        node = tree
        for branch in path[:-1]:
            node = node.setdefault(branch, {})
        if path[-1] in node:
            raise ValueError("duplicate gate observation")
        props = ("runs", "asked", "guardsCalled", "isError", "code", "name", "deniedBy")
        if set(out) != set(props):
            raise ValueError(out)
        def term(k):
            v = out[k]
            if k in ("runs", "asked", "isError") and type(v) is bool:
                return str(v).lower()
            if k == "guardsCalled" and type(v) is int and v >= 0:
                return str(v)
            if k in ("code", "name", "deniedBy") and v is None:
                return "none"
            if k == "deniedBy" and type(v) is int and v >= 0:
                return "some " + str(v)
            if k in ("name", "code") and isinstance(v, str) and v.isascii() and v.isprintable():
                return "some " + json.dumps(v)
            raise ValueError((k, v))
        node[path[-1]] = "⟨" + ",".join(term(k) for k in props) + "⟩"

    def emit(node, depth):
        if depth == len(AXES):
            return node
        branches = tuple((k, emit(v, depth + 1)) for k, v in sorted(node.items()))
        key = (depth, branches)
        if key not in nodes:
            name = "observed" + str(len(nodes))
            nodes[key] = name
            source.append(f"private def {name} (s : Sample) : Observation := match s.{AXES[depth]} with")
            # Share repeated tails, but keep every observed branch explicit. Lean
            # rejects any missing constructor even when all known branches agree.
            by_tail = {}
            for tag, tail in branches:
                by_tail.setdefault(tail, []).append(tag)
            for tail, tags in by_tail.items():
                source.append("  | " + " | ".join(tags) + " => " + tail)
        return nodes[key] + " s"

    root = emit(tree, 0)
    source.append(f"def measured (s : Sample) : Observation := {root}")
    source.extend(["private theorem checked (a : Abort) (p : Pre) (t : GateTool) : checkBlock measured a p t = true := by",
                   "  cases a <;> cases p <;> cases t <;> decide",
                   "theorem certified (i : GateInput) (h : i.guards.length ≤ 3) :",
                   "    ∃ s : Sample, s.input = i ∧ (measured s).wire = Lean.toJson (semantics .late i) :=",
                   "  covers_original_input measured checked i h", "end GateCertificate"])
    return "\n".join(source) + "\n"


def certify_gate(lake):
    sys.path.insert(0, str(Path(os.environ.get("SMH_ROOT", ROOT.parent / "semantic-modeling-harness")).resolve()))
    from smh.domain import Domain
    folder = ROOT / "evidence/gate/unit1-gate"
    requests = list(Domain(json.loads((folder / "domain.json").read_text())).cases())
    wire = "".join(json.dumps(r) + "\n" for r in requests)
    result = subprocess.run([ROOT / "upstream/node_modules/.bin/tsx", "--tsconfig",
                             ROOT / "upstream/tsconfig.json", "probe.ts"], input=wire, cwd=folder,
                            text=True, stdout=subprocess.PIPE, check=True)
    actual = [json.loads(s) for s in result.stdout.splitlines()]
    if [r["id"] for r in actual] != list(range(len(requests))) or len(requests) != 21000:
        raise ValueError("incomplete gate probe")
    data = [(r["input"], a["output"]) for r, a in zip(requests, actual)]
    subprocess.run([lake, "env", "lean", "--stdin"], input=make_proof(data), cwd=ROOT / "lean/properties/gate/unit1-gate",
                   text=True, check=True)
    print("Unit 1: kernel certificate matched all 21,000 inputs and seven output fields", flush=True)
