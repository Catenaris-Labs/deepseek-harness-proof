"""Check the property registry against the Lean sources, the evidence and the findings,
and generate the traceability table in docs/PROPERTIES.md (--write regenerates it)."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
REGISTRY = ROOT / "spec/properties.json"
TABLE = ROOT / "docs/PROPERTIES.md"
STATUS = {
    "holds": "成立",
    "fixed": "原版不成立，修复版成立",
    "fix-outside-baseline": "不成立；补丁不在修复版基线",
    "open": "两个版本都不成立",
}
TOPICS = {
    "gate": "工具调用关卡、可见性与调用身份",
    "isolation": "沙箱、会话与网络隔离",
    "approval": "审批",
    "turns": "回合与队列",
    "recovery": "崩溃恢复与后台任务",
    "agents": "子代理与同批调用",
    "ui": "工具卡与分页",
    "delivery": "文件交付",
    "model": "共享会话模型中的跨单元性质",
    "regression": "修复的回归验证：修复版只在触发条件上与原版不同",
}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:(\[{]+)")


def lean_index():
    """Full declaration name -> (path relative to ROOT, line), including the certificate templates."""
    index = {}
    sources = [*(ROOT / "lean").rglob("*.lean"), *(ROOT / "evidence/shared/certificates").glob("*.lean")]
    for path in sorted(sources):
        if ".lake" in path.parts:
            continue
        ns = []
        for number, line in enumerate(path.read_text().splitlines(), 1):
            words = line.split()
            if words[:1] == ["namespace"]:
                ns.extend(words[1].split("."))
            elif words[:1] == ["end"] and len(words) > 1:
                del ns[len(ns) - len(words[1].split(".")):]
            m = DECL.match(line)
            if m:
                name = m.group(2)
                full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(ns + [name])
                index.setdefault(full, (path.relative_to(ROOT).as_posix(), number))
    return index


def check(props, index):
    errors = []
    ids = [p["id"] for p in props]
    for dup in {i for i in ids if ids.count(i) > 1}:
        errors.append(f"duplicate property id {dup}")
    findings = {int(d.name[:2]): d for d in (ROOT / "findings").iterdir() if d.is_dir() and d.name[:2].isdigit()}
    seen_findings = set()
    for p in props:
        pid = p["id"]
        if p["status"] not in STATUS:
            errors.append(f"{pid}: unknown status {p['status']}")
        for name in p["theorems"] + p.get("counterexamples", []):
            if name not in index:
                errors.append(f"{pid}: no Lean declaration {name}")
        for path in p["evidence"] + ([p["rules"]] if p["rules"] else []):
            if not (ROOT / path).exists():
                errors.append(f"{pid}: missing file {path}")
        if not p["theorems"] and not p.get("counterexamples") and p["status"] != "open":
            errors.append(f"{pid}: a property needs a theorem unless it is an open finding")
        if not p["evidence"] and not p["theorems"]:
            errors.append(f"{pid}: no theorem and no evidence")
        fs = p.get("findings", [])
        if p["status"] == "holds" and fs:
            errors.append(f"{pid}: a property that holds cannot carry findings")
        if p["status"] != "holds" and not fs:
            errors.append(f"{pid}: status {p['status']} needs findings")
        for f in fs:
            if f not in findings:
                errors.append(f"{pid}: no findings folder for issue {f}")
            seen_findings.add(f)
    for f in sorted(set(findings) - seen_findings):
        errors.append(f"issue {f} has no property in the registry")
    units = set()
    for pkg in (ROOT / "lean/properties").glob("*/*"):
        m = re.match(r"unit(\d+)-", pkg.name)
        units.add(int(m.group(1)) if m else "side")
    covered = {p["unit"] for p in props if p["unit"] is not None}
    for u in sorted(units - covered, key=str):
        errors.append(f"unit {u} has no property")
    return errors


def table(props, index):
    def link(path, line=None):
        # A path inside the submodule only resolves on GitHub through the fork at the pinned commit.
        if path.startswith("upstream/"):
            pinned = subprocess.check_output(["git", "-C", str(ROOT / "upstream"), "rev-parse", "HEAD"], text=True).strip()
            rel = f"https://github.com/Catenaris-Labs/deepseek-harness-fork/blob/{pinned}/{path.removeprefix('upstream/')}"
        else:
            rel = Path("../" + path).as_posix()
        return f"{rel}#L{line}" if line else rel

    lines = ["# 性质追溯表", "",
             "本表由 [`check-properties.py`](../evidence/shared/check-properties.py) 根据 "
             "[`spec/properties.json`](../spec/properties.json) 生成，`check.sh` 核对它与源码一致。"
             "每个性质从规则出发，列出证明它的 Lean 定理、原版的反例定理（如有）、真实实现的证据和结论。"
             "每个单元的编号规则都在规则定理文件中写成定理：成立的直接证明，原版违反的在原版模型上证明其否定。"
             "定理链接指向它所在的文件和行。问题编号对应 [`findings/`](../findings/) 中的文件夹。", ""]
    counts = {s: sum(1 for p in props if p["status"] == s) for s in STATUS}
    lines += ["| 结论 | 性质数 |", "| --- | ---: |"] + [f"| {STATUS[s]} | {counts[s]} |" for s in STATUS] + [""]
    for topic, title in TOPICS.items():
        group = [p for p in props if p["id"].split(".")[0] == topic]
        if not group:
            continue
        lines += [f"## {title}", "",
                  "| 性质 | 内容 | 规则 | 定理 | 原版反例 | 证据 | 结论 |",
                  "| --- | --- | --- | --- | --- | --- | --- |"]
        for p in group:
            thm = "、".join(f"[`{n.split('.')[-1]}`]({link(*index[n])})" for n in p["theorems"]) or "—"
            cex = "、".join(f"[`{n.split('.')[-1]}`]({link(*index[n])})" for n in p.get("counterexamples", [])) or "—"
            ev = "、".join(f"[{Path(e).name}]({link(e)})" for e in p["evidence"]) or "—"
            rules = f"[规则]({link(p['rules'])})" if p["rules"] else "—"
            # Every unit states its numbered rules as theorems: UnitN/Spec.lean (unit 4: its certificate).
            if isinstance(p["unit"], int):
                spec = (Path("evidence/shared/certificates/ToolIdentity.lean") if p["unit"] == 4 else
                        next(ROOT.glob(f"lean/properties/*/unit{p['unit']}-*/Unit{p['unit']}/Spec.lean")).relative_to(ROOT))
                rules += f"、[规则定理]({link(spec.as_posix())})"
            label = f"单元 {p['unit']}" if isinstance(p["unit"], int) else ("side-lookup" if p["unit"] else "共享模型")
            status = STATUS[p["status"]]
            if p.get("findings"):
                folders = {int(d.name[:2]): d.name for d in (ROOT / "findings").iterdir() if d.is_dir() and d.name[:2].isdigit()}
                status += "（" + "、".join(f"[第 {f} 处](../findings/{folders[f]}/README.md)" for f in p["findings"]) + "）"
            lines.append(f"| `{p['id']}`<br>{label} | {p['claim']} | {rules} | {thm} | {cex} | {ev} | {status} |")
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    props = json.loads(REGISTRY.read_text())
    index = lean_index()
    errors = check(props, index)
    if errors:
        sys.exit("Property registry errors:\n" + "\n".join(errors))
    current = table(props, index)
    if args.write:
        TABLE.write_text(current)
    elif not TABLE.exists() or TABLE.read_text() != current:
        sys.exit("docs/PROPERTIES.md is out of date. Regenerate it with evidence/shared/check-properties.py --write")
    holds = sum(1 for p in props if p["status"] == "holds")
    theorems = sum(len(p["theorems"]) for p in props)
    print(f"{len(props)} properties ({holds} hold, {len(props) - holds} tied to findings), "
          f"{theorems} cited theorems, every unit and every finding covered")
