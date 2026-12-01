"""Render the per-property source-transfer inventory from the registered declarations."""
import argparse
import json

from check import HERE, ROOT, mappings


def render():
    props = json.loads((ROOT / "spec/properties.json").read_text())
    native = json.loads((HERE / "native-survey.json").read_text())
    notes = dict(line.split("\t") for line in (HERE / "boundaries.tsv").read_text().splitlines()
                 if line and not line.startswith("#"))
    ids = {r["id"] for r in props}
    if set(notes) != ids or set(native["properties"]) != ids:
        raise ValueError("catalog, source survey and scope notes disagree")
    bridge = mappings()
    proof = {n for row in props for n in row["theorems"]}
    neg = {n for row in props for n in row.get("counterexamples", [])}
    names = proof | neg
    if not set(bridge) <= names:
        raise ValueError("unregistered transfer")
    lines = ["# DSH 旧定理与源码的对应", "",
             f"目录共 {len(props)} 项。正向栏涉及 {len(proof)} 个不同声明，反例栏涉及 {len(neg)} 个，"
             f"其中 {len(proof & neg)} 个同时出现。去重共 {len(names)} 个。", "",
             f"已登记源码投影上的迁移证明 {len(bridge)} 个，正向栏 {len(proof & bridge.keys())} 个，"
             f"反例栏 {len(neg & bridge.keys())} 个。另有 {len(names - bridge.keys())} 个声明只有旧模型证明。", "",
             "每条已接入声明列出可在 Lean 中核查的新定理。每行最后一栏注明输入范围、环境假设或仍缺的对应。"
             "同一定理可出现在多项性质下。", "",
             "| 目录性质 | 旧定理 → 源码投影定理 | 适用范围或缺失的实现语义 |",
             "|---|---|---|"]
    for row in props:
        decls = []
        for field, label in [("theorems", ""), ("counterexamples", "反例 ")]:
            for old in row.get(field, []):
                target = "`" + bridge[old] + "`" if old in bridge else "仅模型"
                decls.append(f"{label}`{old}` → {target}")
        lines.append("| `" + row["id"] + "` | " + "<br>".join(decls) + " | " + notes[row["id"]] + " |")
    return "\n".join(lines) + "\n", sorted(names - bridge.keys())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh COVERAGE.md")
    parser.add_argument("--require-all", action="store_true", help="fail if any declaration has no transfer")
    args = parser.parse_args()
    content, missing = render()
    dest = HERE / "COVERAGE.md"
    if args.write:
        dest.write_text(content)
    elif dest.read_text() != content:
        raise SystemExit("COVERAGE.md is stale")
    print(f"Undischarged source transfers: {len(missing)}")
    if args.require_all and missing:
        raise SystemExit(1)
