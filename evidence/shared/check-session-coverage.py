"""Check the documented session entry points against the pinned smh declaration inventory."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import os
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
SMH_ROOT = Path(os.environ.get("SMH_ROOT", ROOT.parent / "semantic-modeling-harness")).resolve()
sys.path.insert(0, str(SMH_ROOT))
from smh import model, view

DOC = ROOT / "docs/LEAN-MODEL-COVERAGE.md"
BEGIN = "<!-- session-coverage:begin -->"
END = "<!-- session-coverage:end -->"


def inventory():
    protocol_file = ROOT / "lean/model/Model/Protocols.lean"
    protocols = {d["name"]: [] for d in view.declarations(str(protocol_file))
                 if d["kind"] == "def" and "Smh.Machine" in d["text"]}
    counts = Counter()
    rows = []
    host_rows = []
    for number in [*range(1, 53), None]:
        if number:
            (package,) = ROOT.glob(f"lean/properties/*/unit{number}-*")
            stem = f"Unit{number}"
        else:
            package, stem = ROOT / "lean/properties/gate/side-lookup", "Side"
        # Each unit keeps its semantic model and its proofs in two files.
        sources = [package / stem / "Model.lean", package / stem / "Proofs.lean"]
        path = sources[1]
        label = str(number or "side-lookup")
        declarations = [d for source in sources for d in view.declarations(str(source))]
        definitions = {d["name"]: d for d in declarations if d["kind"] == "def"}
        laws = {d["name"]: d["text"] for d in declarations if d["kind"] == "theorem"}
        mixed = {d["name"]: d["text"] for d in declarations
                 if d["kind"] == "theorem" and ".Tracks " in d["text"].partition(":=")[0]}
        if not mixed:
            raise ValueError(f"{label} has no field theorem for arbitrary SessionOp sequences")
        entries = defaultdict(list)
        implementations = {}
        for r in (r for source in sources for r in model.refinements(str(source), str(package))):
            counts["function" if r["fn"] else "machine"] += 1
            if r["fn"]:
                entries["function"].append(f"`{r['name']}`")
                continue
            declaration = definitions[r["name"]]["text"]
            shared = set(re.findall(r"\bModel\.(\w+)", declaration))
            # Classify the source machine, never a name mentioned only by the
            # target or proof. Unrecognized sources remain component refinements.
            source = re.match(r"Smh\.Refinement\s+\(?Model\.(\w+)", r["type"])
            category = {
                "sessionMachine": "full", "hostJournal": "full", "scopedHost": "scoped",
                "sessionProtocol": "restricted", "inFlightProtocol": "restricted",
            }.get(source.group(1) if source else None, "component")
            if "observedSession" in shared or (source and source.group(1) == "observedSession"):
                # A trace observer holds for any decoder and target, so it is not semantic evidence.
                raise ValueError(f"{label}: {r['name']} is a trace observer; project live session state instead")
            if category == "full" and re.search(r"Model\.(?:protocolExecution|liveExecution)\b", r["type"]):
                category = "coupled"
            implementations[r["name"]] = category
            if category == "component":
                name = r["name"]
                signature = laws.get(name + "InHost", "").split(":=", 1)[0]
                if not re.search(r"Model\.HostSubstitution\s+\(?" + re.escape(name) + r"\b", signature):
                    raise ValueError(f"{label}: missing Host substitution theorem for {name}")
                entries["substitution"].append(f"`{name}InHost`")
                native = name + "Native"
                if native in laws:
                    if not re.search(r"Model\.NativeAgreement\s+\(?" + re.escape(name) + r"\b",
                                     laws[native].split(":=", 1)[0]):
                        raise ValueError(f"{label}: wrong concrete source for {native}")
                    entries["native"].append(f"`{native}`")
                    counts["native"] += 1
            if category == "restricted":
                field = r["name"]
                companion = mixed.get(field + "Mixed", "")
                if not re.search(r"\b" + re.escape(field) + r"\b[^()\n]*\)?\.state", companion):
                    raise ValueError(f"{label}: missing arbitrary-trace theorem for {field}.state")
            for name in protocols.keys() & shared:
                if label not in protocols[name]:
                    protocols[name].append(label)
            entries[category].append(f"`{r['name']}`")
            counts[category] += 1
        for field, kind in implementations.items():
            if kind == "restricted":
                execution = {("5", "answerInputs"): "answerExecution", ("29", "completionInputs"): "completionExecution",
                             ("14", "claimInputs"): "claimExecution", ("21", "claimInputs"): "claimExecution",
                             ("1", "sessionField"): "guardsAcrossSession",
                             ("13", "durableReceipt"): "receiptAcrossSession",
                             ("46", "durableReceipt"): "receiptAcrossSession"}.get((label, field), field + "Execution")
                statement = laws.get(field + "InHost", "").split(":=", 1)[0]
                if "Model.HostReplayLaw" not in statement or not re.search(r"\b" + re.escape(execution) + r"\b", statement):
                    raise ValueError(f"{label}: missing routed Host replay theorem for {field}")
                entries["routed"].append(f"`{field}InHost`")
                if implementations.get(execution) not in ("full", "coupled"):
                    raise ValueError(f"{label}: no full-alphabet execution for {field}")
                if implementations[execution] == "coupled":
                    signature = definitions[execution]["text"].partition(":=")[0]
                    if not re.search(r"\b" + re.escape(field) + r"\b", signature):
                        raise ValueError(f"{label}: {execution} must use {field}'s unit transition")
        entries["mixed"] = [f"`{name}`" for name in mixed]
        counts["mixed"] += len(mixed)
        categories = ["full", "coupled", "scoped", "restricted", "mixed", "function"]
        if not any(entries[key] for key in ("full", "coupled")):
            raise ValueError(f"{label} has no full-alphabet unit execution")
        host_rows.append(f"| {label} | " +
                         " | ".join("、".join(entries[key]) or "—" for key in ("routed", "substitution", "native")) + " |")
        rows.append(f"| [{label}](../{path.relative_to(ROOT)}) | " +
                    " | ".join("、".join(entries[key]) or "—" for key in categories) + " |")
    # A protocol that the shared session model itself composes counts as one consumer.
    model_sources = [f.read_text() for f in (ROOT / "lean/model/Model").rglob("*.lean") if f.name != "Protocols.lean"]
    for name, users in protocols.items():
        if any(re.search(r"\b" + re.escape(name) + r"\b", text) for text in model_sources):
            users.append("共享会话模型")
    solitary = sorted(name for name, users in protocols.items() if len(set(users) - {"side-lookup"}) < 2)
    if solitary:
        raise ValueError(f"Shared protocols with fewer than two semantic unit consumers: {solitary}")
    semantic = counts['machine']
    header = (f"按各精化原本接收的输入分类，共 {semantic} 条语义状态机精化。其中 {counts['full']} 条直接投影完整事件，"
              f"{counts['coupled']} 条以完整事件驱动带领域状态的单元机器，"
              f"{counts['scoped']} 条投影已登记的 Host 窗口，{counts['restricted']} 条只允许显式编码的会话事件，"
              f"{counts['component']} 条连接组件或局部协议。前述 {counts['restricted']} 条各有全 Host 事件重放定理，"
              f"{counts['component']} 条各有组件替换后 Host 操作与状态相等的定理，明细见本节末表。另有 {counts['function']} 条函数精化。"
              f"53 个工程另有 {counts['mixed']} 条字段定理把实际读取值接到完整会话事件序列。"
              "只过滤事件记录、不读取会话状态的记录观察器不算语义证据，检查会拒绝它们。")
    lines = [header, "", "| 协议 | 直接引用的语义精化所在工程 |", "| --- | --- |"]
    for name, consumers in sorted(protocols.items()):
        lines.append(f"| `{name}` | {'、'.join(consumers) or '—'} |")
    lines += ["", "| 工程 | 完整事件直接投影 | 完整事件带领域状态 | 已登记 Host 窗口 | 指定事件集 | 任意交错的字段定理 | 单次函数等式 |",
              "| --- | --- | --- | --- | --- | --- | --- |", *rows]
    lines += ["", f"以下 {counts['restricted']} 条定理从任意起始 Host 和任意长度的路由输入推出原生会话的读值。"
              f"{counts['component']} 条组件替换定理在所有使用公开视图的 Host 客户端中保持整个 Host 状态。"
              f"其中 {counts['native']} 条另给出了固定的原生解码以及独立重放具体组件的等式。", "",
              "| 工程 | 任意 Host 输入重放 | 组件在 Host 中的替换 | 固定原生输入的具体组件重放 |",
              "| --- | --- | --- | --- |", *host_rows]
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    intro, rest = DOC.read_text().split(BEGIN)
    old, outro = rest.split(END)
    current = "\n\n" + inventory() + "\n\n"
    if args.write:
        DOC.write_text(intro + BEGIN + current + END + outro)
    elif old != current:
        sys.exit("Session inventory changed. Review it with evidence/shared/check-session-coverage.py --write")
    print(current.strip().splitlines()[0])
    # The homepage counts written declarations. Lean's axiom audit also
    # includes generated equation theorems, so it reports a different total.
    written = []
    for area in ("lean/properties", "lean/model"):
        written.append(sum(d["kind"] in ("theorem", "lemma")
                           for file in (ROOT / area).rglob("*.lean") if ".lake" not in file.parts
                           for d in view.declarations(str(file))))
    print(f"Hand-written Lean theorems: {written[0]} unit + {written[1]} shared = {sum(written)}")
