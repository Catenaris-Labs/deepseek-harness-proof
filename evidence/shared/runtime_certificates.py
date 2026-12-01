"""Kernel-check total functions of fresh production observations in an isolated baseline."""
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from lean_terms import LAKE, boolean, ctor, record, seq, string, tup, word

ROOT = Path(__file__).resolve().parents[2]
SUPPORT = ROOT / "evidence/shared"


def sdk_output(observation):
    def fields(o, *keys):
        if set(o) != set(keys):
            raise ValueError(("unexpected SDK fields", o))
        return [o[k] for k in keys]

    def identity(o, tag):
        sid, call, extra = fields(o, "sessionId", "callId", tag)
        return record(record(record(string(sid)), record(string(call))), string(extra))

    def call(o):
        outcomes, result = fields(o, "outcomes", "result")
        return record(seq(outcomes, string), string(result))

    def step(o):
        a, b, executions = fields(o, "a", "b", "executions")
        return record(record(call(a), call(b)), seq(executions, lambda e: identity(e, "marker")))

    requests, asks, steps = fields(observation, "requests", "asks", "steps")
    def request(req):
        return identity(req, "toolName")
    return record(seq(requests, request), seq(asks, request), seq(steps, step))


def source(template, label, axes, result, spec, rows, definitionally=False, seeded=False, regression=None):
    # The finite argument types are independent of the probe. No default branch:
    # a missing input is rejected even if all other rows happen to agree.
    lines = [(SUPPORT / "certificates" / (template + ".lean")).read_text(),
             f"namespace {template}Certificate",
             "open Unit5" if template == "Sdk" else "",
             "set_option maxHeartbeats 9000000", "set_option maxRecDepth 16384",
             "set_option autoImplicit false"]
    literals = {}
    equations = {}
    for path, obs in rows:
        if path in equations or len(path) != len(axes):
            raise ValueError(("duplicate or malformed input", path))
        if obs not in literals:
            name = "sample" + str(len(literals))
            lines.append(f"private def {name} : {result} := {obs}")
            literals[obs] = name
        equations[path] = literals[obs]
    # Split on the first argument to keep large two-word matches economical.
    groups = {}
    for path, observed in equations.items():
        groups.setdefault(path[0], []).append((path[1:], observed))
    inputs = " → ".join(axes)
    remaining = " → ".join([*axes[1:], result])
    for idx, group in enumerate(groups.values()):
        if len(axes) > 1:
            lines.append(f"private def block{idx} : {remaining}")
            lines.extend(f"  | {', '.join(tail)} => {val}" for tail, val in group)
    lines.append(f"def measured : {inputs} → {result}")
    for idx, (first, group) in enumerate(groups.items()):
        lines.append(f"  | {first} => " + (f"block{idx}" if len(axes) > 1 else group[0][1]))
    names = [f"x{i}" for i in range(len(axes))]
    binders = " ".join(f"({n} : {t})" for n, t in zip(names, axes))
    args = " ".join(names)
    eq = f"measured {args} = {spec} {args}"
    if seeded:
        eq = f"(measured {args}).2 = {spec} {args} (measured {args}).1"
    lines.append(f"theorem {label} : ∀ {binders}, {eq}")
    proof = "rfl" if seeded or definitionally else "by decide"
    lines.extend(f"  | {', '.join(path)} => {proof}" for path in equations)
    lines.append(f"#print axioms {label}")
    if regression is not None:
        # The fixed implementation meets the original specification outside the fix's trigger.
        # The template's frame theorem relates the two specifications; this certificate supplies the rest.
        original = regression["original"]
        claim = (f"(measured {args}).2 = {original} {args} (measured {args}).1" if seeded
                 else f"measured {args} = {original} {args}")
        lines += [f"theorem {label}Regression : ∀ {binders}, {regression['trigger']} = false → {claim} := by",
                  f"  intro {args} h",
                  f"  exact ({label} {args}).trans ({regression['frame']})",
                  f"#print axioms {label}Regression"]
    lines.append(f"end {template}Certificate")
    return "\n".join(lines) + "\n"


def check(unit, template, label, axes, result, spec, rows, *, controls=False, definitionally=False, seeded=False,
          regression=None):
    if not rows:
        raise ValueError(f"Unit {unit}: empty certificate input for {label}")
    project, = ROOT.glob(f"lean/properties/*/unit{unit}-*")
    def compile(data):
        return subprocess.run([LAKE, "env", "lean", "--stdin"], cwd=project, text=True, capture_output=True,
                              input=source(template, label, axes, result, spec, data, definitionally, seeded,
                                           regression))
    start = time.monotonic()
    run = compile(rows)
    if run.returncode or "warning:" in run.stdout or label not in run.stdout:
        raise RuntimeError((run.stdout + run.stderr)[:4000])
    audit = run.stdout.strip().splitlines()
    expected_names = [label] + ([label + "Regression"] if regression is not None else [])
    if [line.split("'")[1].rsplit(".", 1)[-1] for line in audit] != expected_names:
        raise ValueError(audit)
    for line in audit:
        if "does not depend on any axioms" in line:
            continue
        axioms = re.search(r"depends on axioms: \[([^\]]*)\]", line)
        if axioms is None or set(axioms[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(line)
    print(f"Unit {unit}: {label}, {len(rows)} inputs certified ({time.monotonic()-start:.1f}s)", flush=True)
    if regression is not None:
        print(f"Unit {unit}: {label}Regression, the fixed implementation meets the original specification "
              f"outside the trigger", flush=True)
    if controls:
        for tag, altered, diagnostic in [
                ("missing input", rows[1:], "missing cases"),
                ("changed writer result", [(rows[0][0], tup("[]","[]","[]","false",string("completed"))), *rows[1:]],
                 "false")]:
            wrong = compile(altered)
            if wrong.returncode != 1 or diagnostic not in (wrong.stdout + wrong.stderr).lower():
                raise RuntimeError(f"unexpected {tag} control: {wrong.stdout[:1000]}")
            print(f"Unit {unit}: kernel rejected {tag}", flush=True)


def probe(host, script, *, stdin="", args=()):
    proc = subprocess.run(["node", "--import", host / "node_modules/tsx/dist/loader.mjs", script.resolve(), *args],
                          cwd=host, env={**os.environ, "TSX_TSCONFIG_PATH": str(host / "tsconfig.json")},
                          input=stdin, text=True, stdout=subprocess.PIPE, check=True)
    return [json.loads(line) for line in proc.stdout.splitlines()]


def decision(d):
    return ctor({"allowed-once": "allowed", "rejected": "rejected", "cancelled": "cancelled"}[d])


def recovery_row(row):
    i, frames = row["input"], row["output"]["steps"]
    # Extract the crash/retry schedule from the production request, not a row number.
    ops = i["steps"].copy()
    if ops.pop(0) != "submit" or ops.pop() != "submit":
        raise ValueError(ops)
    cut = "queued"
    if ops[0] == "claim":
        ops.pop(0)
        cut = "claimed"
        if ops[0] == "recordUser":
            ops.pop(0)
            cut = "recorded"
    retries = []
    while ops:
        retry = ops[0] == "submit"
        if retry:
            ops.pop(0)
        if ops.pop(0) != "restart":
            raise ValueError(ops)
        retries.append(retry)
    prompt = i["prompt"]
    if not prompt["messageId"] or not prompt["requestId"]:
        raise ValueError(prompt)
    def identity(p):
        return tup(string(p["requestId"]), string(p["messageId"]))

    def frame(f):
        receipt = f["receipt"]
        appended = f["appended"]
        if appended is not None and (type(appended) is not int or appended < 0):
            raise ValueError(appended)
        if f["stepQueue"] + f["turnQueue"] != f["queued"]:
            raise ValueError("queue observation disagrees with the recorded combined queue")
        return tup("none" if receipt is None else "some " + boolean(receipt),
                   "none" if appended is None else "some " + str(appended),
                   *(seq(f[k], identity) for k in ("stepQueue","turnQueue","users")))
    return (boolean(i["atStep"]), ctor(cut), word(retries, boolean)), tup(identity(prompt),seq(frames, frame))


def fix(patched, trigger, original, frame):
    """Regression claim for the fixed baseline: trigger predicate, original specification and frame proof term."""
    return {"trigger": trigger, "original": original, "frame": frame} if patched else None


def certify_baseline(host, directory, patched):
    tag = "patched" if patched else "original"
    flag = boolean(patched)
    stage = directory / "certificates"
    stage.mkdir()
    (stage / "upstream").symlink_to(host, target_is_directory=True)
    def stage_probe(path):
        dest = stage / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, dest)
        return dest

    stage_probe("evidence/shared/probe-stream.mjs")
    tool = stage_probe("evidence/gate/unit4-args/probe.ts")
    stage_probe("evidence/gate/unit4-args/package.json")
    domain = json.loads((ROOT / "evidence/gate/unit4-args/domain.json").read_text())["fields"]
    cases = [dict(zip(domain, edits)) for edits in itertools.product(*(v["enum"] for v in domain.values()))]
    protocol = "".join(json.dumps({"id": i, "input": case}) + "\n" for i, case in enumerate(cases))
    samples = probe(host, tool, stdin=protocol)
    if [sample["id"] for sample in samples] != list(range(len(cases))):
        raise ValueError("incomplete or reordered unit 4 probe responses")
    rows = []
    for case, sample in zip(cases, samples):
        o = sample["output"]
        def pair(stage):
            return tup(string(o[stage + "Tool"]), string(o[stage + "Text"]))
        body = "none" if o["executedTool"] is None and o["executedText"] is None else "some " + pair("executed")
        optional = lambda v: "none" if v is None else "some " + string(v)
        rows.append((tuple(map(ctor, case.values())),
                     tup(body, pair("logged"), pair("observed"), optional(o["renderedText"]),
                         boolean(o["isError"]), optional(o["code"]))))
    check(4, "ToolIdentity", tag+"ToolIdentity", ["Action"]*4, "Observation", "execute "+flag, rows,
          regression=fix(patched, "trigger x0 x1 x2 x3", "execute false", "frame x0 x1 x2 x3 h"))
    if patched:
        # Deliberately omit post-policy. Its write after body entry changes the returned result.
        code = source("ToolIdentity", "fixedControl", ["Action"]*4, "Observation", "execute true", rows)
        code += """namespace ToolIdentityCertificate
def omitsPost (p g w _ : Action) := trigger p g w .keep
example : omitsPost .keep .keep .keep .replaceArgs = false →
    measured .keep .keep .keep .replaceArgs = execute false .keep .keep .keep .replaceArgs := by decide
end ToolIdentityCertificate
"""
        project, = ROOT.glob("lean/properties/gate/unit4-*")
        control = subprocess.run([LAKE, "env", "lean", "--stdin"], cwd=project, input=code,
                                 text=True, capture_output=True)
        if control.returncode != 1 or "is false" not in control.stdout or "fixedControl" not in control.stdout:
            raise RuntimeError("unexpected wrong-trigger control: " + control.stdout[:1000])
        print("Unit 4: kernel rejected the trigger omitting post-policy replacement", flush=True)

    phases = ("pre", "guard", "wrapper", "post")
    slots = ("name", "arguments", "callId", "rootCallId", "agent", "toolSet", "parent", "schema",
             "token", "deferContext", "concludeTurn", "signal")
    paths = list(itertools.product(slots, *[(False, True)] * len(phases)))
    protocol = "".join(json.dumps({"id": i, "input": {"field": slot, "writes": dict(zip(phases, mask))}}) + "\n"
                       for i, (slot, *mask) in enumerate(paths))
    samples = probe(host, tool, stdin=protocol)
    if [row["id"] for row in samples] != list(range(len(paths))):
        raise ValueError("incomplete or reordered unit 4 field recordings")
    field_rows = [(tuple(map(ctor, path)), seq(row["output"], lambda x: "none" if x is None else "some " + boolean(x)))
                  for path, row in zip(paths, samples)]
    check(4, "ToolIdentity", tag+"ExecutionFields", ["Field"]+["Bool"]*4, "List (Option Bool)",
          "writes "+flag, field_rows, regression=fix(patched, "fieldTrigger x0 x1 x2 x3 x4",
          "writes false", "fieldFrame x0 x1 x2 x3 x4 h"))

    if patched:
        # A predicate that exempts parent writes would certify the original writable slot here.
        control_source = source("ToolIdentity", "fieldControl", ["Field"]+["Bool"]*4, "List (Option Bool)",
                                "writes true", field_rows)
        control_source += """namespace ToolIdentityCertificate
def omitsParent (f : Field) (p g w t : Bool) := f != .parent && fieldTrigger f p g w t
example : omitsParent .parent false false true false = false →
    measured .parent false false true false = writes false .parent false false true false := by decide
end ToolIdentityCertificate
"""
        control = subprocess.run([LAKE, "env", "lean", "--stdin"], cwd=project, input=control_source,
                                 text=True, capture_output=True)
        if control.returncode != 1 or "is false" not in control.stdout or "fieldControl" not in control.stdout:
            raise RuntimeError("unexpected field-trigger control: " + control.stdout[:1000])
        print("Unit 4: kernel rejected the trigger omitting parent writes", flush=True)

    writer = host / "packages/core/agent-loop/tests/certificate-batch.mjs"
    shutil.copyfile(SUPPORT / "record-batch.mjs", writer)
    rows = []
    for row in probe(host, writer):
        o = row["output"]
        fields = [seq(o[k], string) for k in ("bodies", "declarations", "results")]
        rows.append(((word(row["input"], ctor),), tup(*fields, boolean(o["readable"]), string(o["end"]))))
    check(31, "Batch", tag+"Writer", ["Word"], "WriterFrame", "writer "+flag, rows, controls=True,
          regression=fix(patched, "trigger x0", "writer false", "(frame x0).mpr h"))
    stage_probe("evidence/shared/compare-predictions.mjs")
    readback = stage_probe("evidence/agents/unit31-same-turn-calls/compare-readback.mjs")
    rows = [(tuple(word(w, ctor) for w in row["input"]), boolean(row["output"]))
            for row in probe(host, readback, args=["--record"])]
    check(31, "Batch", tag+"Reader", ["Word","Word"], "Bool", "reader", rows)

    recovery = stage_probe("evidence/shared/record-inbox-recovery.mjs")
    rows = [recovery_row(r) for r in probe(host, recovery, args=["--certificate"])]
    check(21, "Recovery", tag+"Recovery", ["Bool","Cut","Restarts"], "Observation", "expected "+flag, rows, seeded=True,
          regression=fix(patched, "trigger x1", "expected false", "frame x0 x1 x2 (measured x0 x1 x2).1 h"))

    rows = []
    for row in probe(host, stage_probe("evidence/shared/record-approval-audit.mjs")):
        order, cut, a, b, twice = row["input"]
        args = (ctor(order), ctor(["zero","one","two","three","four"][cut]), decision(a), decision(b), boolean(twice))
        frames = seq(row["output"], lambda ds: seq(ds, lambda v: tup(string(v[0]),decision(v[1]))))
        rows.append((args, frames))
    check(23, "ApprovalAudit", tag+"Audit", ["Order","Cut","Model.ReplyDecision","Model.ReplyDecision","Bool"],
          "List (List (String × Model.ReplyDecision))", "expected "+flag, rows,
          regression=fix(patched, "trigger x0 x1", "expected false", "(frame x0 x1 x2 x3 x4).mpr h"))

    payloads = [".empty",".alpha",".beta",".abc"]
    urls = [".missing",".stale", *[".version "+x for x in payloads]]
    rows = []
    for row in probe(host, stage_probe("evidence/shared/record-file-versions.mjs")):
        meta, body, url = row["input"]
        o = row["output"]
        if "ok" in o:
            if any(type(x) is not int or not 0 <= x <= 255 for x in o["ok"]):
                raise ValueError(o)
            response = ".ok "+seq(o["ok"], str)
        else:
            response = ".redirect "+string(o["redirect"])
        rows.append(((payloads[meta],payloads[body],urls[url]),response))
    check(25, "FileVersion", tag+"FileVersion", ["Payload","Payload","Url"], "Unit25.MediaResult", "expected "+flag, rows,
          regression=fix(patched, "trigger x0 x1", "expected false", "(frame x0 x1 x2).mpr h"))

    if patched:
        sdk = "evidence/approval/unit5-approval-binding/"
        stage_probe(sdk+"package.json")
        subject = stage_probe(sdk+"probe.ts")
        fields = json.loads((ROOT / sdk / "domain.json").read_text())["fields"]
        requests = [dict(zip(fields, xs)) for xs in itertools.product(*(f["enum"] for f in fields.values()))]
        wire = "".join(json.dumps({"id":i,"input":x})+"\n" for i,x in enumerate(requests))
        actual = probe(host, subject, stdin=wire)
        if [r["id"] for r in actual] != list(range(len(requests))):
            raise ValueError("missing SDK probe inputs")
        rows = [(tuple(map(ctor, s.values())), sdk_output(o["output"])) for s,o in zip(requests,actual)]
        check(5, "Sdk", "sdkApproval", ["Placement","Model.ApprovalSlot","Plan","Plan","ReplySchedule"],
              "SdkApprovalOutput", "expected", rows, definitionally=True)
