"""Generate the bilingual method flowchart and splice it into site/index.html.

Two layouts per language: a horizontal one for wide screens and a vertical one
for narrow screens. The page shows one of them by CSS media query.

Usage: python3 site/flowchart.py site/index.html
"""
import sys
from html import escape
from pathlib import Path

TITLE = {
    "zh": "方法流程图。阶段一语义建模：把 TypeScript 代码翻译成 Lean 语义模型，用同样的输入与真实代码对照（差分测试），不一致就改语义模型。阶段二证明：从文档写出规格，证明语义模型满足规格；不满足时把反例拿到真实代码上复现，确认是代码的 bug，修复后重新走两个阶段",
    "en": "Method flowchart. Phase 1, semantic modelling: the TypeScript code is translated into a Lean semantic model and compared with the real code on the same inputs (differential testing); a mismatch means the model is wrong. Phase 2, proof: a specification is written from the docs and proved of the model; where it fails, the counterexample is reproduced on the real code to confirm a bug, which is fixed and taken through both phases again",
}

# Labels for the vertical layout (boxes up to 368 wide).
TALL = {
    "zh": {
        "phase1": "阶段一 · 语义建模", "phase2": "阶段二 · 证明",
        "code": ["真实代码", "TypeScript"],
        "model": ["翻译成 Lean 语义模型", "描述代码的实际行为"],
        "compare": ["对照（差分测试）", "给两边同样的输入，比较结果", "（四种方法，见下方）"],
        "agree": ["一致", "语义模型忠实于代码"],
        "mismatch": ["不一致", "语义模型没写对 → 改模型"],
        "docs": ["读官方文档", "README、代码注释"],
        "spec": ["写下规格", "编号规则，注明出处", "有歧义就每种读法各写一条"],
        "prove": ["证明：语义模型满足规格吗？", "对所有输入，由 Lean 检查"],
        "holds": ["满足", "代码满足规格"],
        "fails": ["不满足 → 找到 bug", "反例在真实代码上复现"],
        "fix": ["修代码", "修复版重新走两个阶段", "并证明只改了该改的"],
    },
    "en": {
        "phase1": "Phase 1 · Semantic modelling", "phase2": "Phase 2 · Proof",
        "code": ["Real code", "TypeScript"],
        "model": ["Translate into Lean", "what the code actually does"],
        "compare": ["Compare (differential testing)", "same inputs to both sides, do results match?", "(four methods, see below)"],
        "agree": ["Match", "model is faithful"],
        "mismatch": ["Mismatch", "model is wrong → fix it"],
        "docs": ["Read the official docs", "READMEs, code comments"],
        "spec": ["Write the specification", "numbered rules with sources", "one per reading if unclear"],
        "prove": ["Prove: does the model meet the spec?", "for every input, checked by Lean"],
        "holds": ["Holds", "code meets the spec"],
        "fails": ["Fails → bug found", "reproduced on the real code"],
        "fix": ["Fix the code", "rerun both phases", "and prove the fix is narrow"],
    },
}

# Labels for the horizontal layout, where most boxes are narrower.
WIDE = {
    "zh": {
        "phase1": "阶段一 · 语义建模", "phase2": "阶段二 · 证明",
        "again": "改完再对照", "rerun": "修复版重新走两个阶段",
        "code": ["真实代码", "TypeScript"],
        "model": ["Lean 语义模型", "由代码翻译而来", "描述实际行为"],
        "compare": ["对照（差分测试）", "给两边同样的输入", "比较结果是否一致", "（四种方法，见下方）"],
        "agree": ["一致", "语义模型", "忠实于代码"],
        "mismatch": ["不一致", "语义模型没写对 → 改模型"],
        "docs": ["读官方文档", "README、注释"],
        "spec": ["写下规格", "编号规则，注明出处", "有歧义就每种读法各写一条"],
        "prove": ["证明：语义模型满足规格吗？", "对所有输入，由 Lean 检查"],
        "holds": ["满足", "代码满足规格"],
        "fails": ["不满足 → bug", "反例在真实", "代码上复现"],
        "fix": ["修代码", "修复版重新", "走两个阶段，", "证明只改了该改的"],
    },
    "en": {
        "phase1": "Phase 1 · Semantic modelling", "phase2": "Phase 2 · Proof",
        "again": "compare again", "rerun": "the patched build goes through both phases again",
        "code": ["Real code", "TypeScript"],
        "model": ["Semantic model", "in Lean, translated", "from the code"],
        "compare": ["Compare", "(differential testing)", "same inputs, same results?", "four methods, see below"],
        "agree": ["Match", "model is", "faithful"],
        "mismatch": ["Mismatch", "model wrong → fix it"],
        "docs": ["Read the docs", "READMEs, comments"],
        "spec": ["Write the specification", "numbered rules with sources", "one rule per reading if unclear"],
        "prove": ["Prove: does the model meet the spec?", "for every input, checked by Lean"],
        "holds": ["Holds", "code meets", "the spec"],
        "fails": ["Fails → bug", "reproduced on", "the real code"],
        "fix": ["Fix the code", "rerun both", "phases; prove", "the fix is narrow"],
    },
}


def box(x, y, w, h, kind, lines):
    out = [f'<rect class="fc-{kind}" x="{x}" y="{y}" width="{w}" height="{h}" rx="10"/>']
    gap = 17
    top = y + h / 2 - (len(lines) - 1) * gap / 2
    for i, text in enumerate(lines):
        cls = "fc-t" if i == 0 else "fc-s"
        out.append(f'<text class="{cls}" x="{x + w / 2}" y="{top + i * gap}" text-anchor="middle" '
                   f'dominant-baseline="central">{escape(text)}</text>')
    return out


def panel(x, y, w, h, label):
    return [f'<rect class="fc-panel" x="{x}" y="{y}" width="{w}" height="{h}" rx="14"/>',
            f'<text class="fc-phase" x="{x + 16}" y="{y + 20}" dominant-baseline="central">{escape(label)}</text>']


def frame(lang, layout, width, height, parts):
    a, b = f"ah-{lang}-{layout}", f"al-{lang}-{layout}"
    def marker(mid, cls):
        return (f'<marker id="{mid}" viewBox="0 0 12 12" refX="10" refY="6" markerWidth="12" markerHeight="12" '
                f'markerUnits="userSpaceOnUse" orient="auto-start-reverse">'
                f'<path d="M1 1.5 L11 6 L1 10.5 L3.5 6 z" class="{cls}"/></marker>')
    defs = f'<defs>{marker(a, "fc-head")}{marker(b, "fc-head-loop")}</defs>'
    body = "".join(parts).replace("url(#AH)", f"url(#{a})").replace("url(#AL)", f"url(#{b})")
    return (f'<svg lang="{lang}" class="flow flow-{layout}" viewBox="0 0 {width} {height}" role="img" '
            f'aria-label="{escape(TITLE[lang])}" xmlns="http://www.w3.org/2000/svg">{defs}{body}</svg>')


def arrow(points, dashed=False, radius=10):
    """An orthogonal route through `points` with rounded corners, ending in an arrowhead."""
    d = [f"M{points[0][0]} {points[0][1]}"]
    for prev, corner, nxt in zip(points, points[1:], points[2:]):
        def toward(a, b, r):
            dx, dy = b[0] - a[0], b[1] - a[1]
            length = max(abs(dx), abs(dy))
            r = min(r, length / 2)
            return (a[0] + (dx > 0) * r - (dx < 0) * r, a[1] + (dy > 0) * r - (dy < 0) * r)
        before = toward(corner, prev, radius)
        after = toward(corner, nxt, radius)
        d.append(f"L{before[0]} {before[1]} Q{corner[0]} {corner[1]} {after[0]} {after[1]}")
    d.append(f"L{points[-1][0]} {points[-1][1]}")
    head = "AL" if dashed else "AH"
    return f'<path class="fc-line{" fc-dashed" if dashed else ""}" d="{" ".join(d)}" marker-end="url(#{head})"/>'


def note(x, y, text, on_panel=False):
    """A short label sitting on a line, with a halo in the colour behind it."""
    cls = "fc-note fc-note-panel" if on_panel else "fc-note"
    return f'<text class="{cls}" x="{x}" y="{y}" text-anchor="middle" dominant-baseline="central">{escape(text)}</text>'


def tall(lang):
    """Full-width (16..384) and half-width (16..194, 206..384) boxes, 56 or 66 high."""
    t = TALL[lang]
    p = []
    p += panel(4, 4, 418, 332, t["phase1"])
    p += box(16, 36, 368, 50, "box", t["code"])
    p.append(arrow([(105, 86), (105, 105)]))
    p.append(arrow([(295, 86), (295, 181)]))
    p += box(16, 106, 178, 56, "key", t["model"])
    p.append(arrow([(105, 162), (105, 181)]))
    p += box(16, 182, 368, 66, "key", t["compare"])
    p.append(arrow([(105, 248), (105, 267)]))
    p.append(arrow([(295, 248), (295, 267)]))
    p += box(16, 268, 178, 56, "ok", t["agree"])
    p += box(206, 268, 178, 56, "warn", t["mismatch"])
    p.append(arrow([(384, 296), (408, 296), (408, 215), (385, 215)], dashed=True, radius=8))
    # The fix box says that the patched build goes through both phases again.
    p += panel(4, 348, 418, 412, t["phase2"])
    p += box(206, 380, 178, 50, "box", t["docs"])
    p.append(arrow([(295, 430), (295, 445)]))
    p += box(206, 446, 178, 66, "box", t["spec"])
    p.append(arrow([(150, 324), (150, 531)]))
    p.append(arrow([(295, 512), (295, 531)]))
    p += box(16, 532, 368, 56, "key", t["prove"])
    p.append(arrow([(105, 588), (105, 607)]))
    p.append(arrow([(295, 588), (295, 607)]))
    p += box(16, 608, 178, 56, "ok", t["holds"])
    p += box(206, 608, 178, 56, "warn", t["fails"])
    p.append(arrow([(295, 664), (295, 681)]))
    p += box(206, 682, 178, 66, "ok", t["fix"])
    return frame(lang, "tall", 426, 766, p)


def wide(lang):
    """Three aligned rows across both phases: inputs, the main line, outcomes."""
    t = WIDE[lang]
    p = []
    # Rows: top y56 h64, middle y156 h80, bottom y272 h72.
    p += panel(20, 8, 572, 352, t["phase1"])
    p += box(40, 56, 170, 64, "box", t["code"])
    p.append(arrow([(125, 120), (125, 155)]))
    p.append(arrow([(210, 88), (341, 88), (341, 155)]))
    p += box(40, 156, 170, 80, "key", t["model"])
    p.append(arrow([(210, 196), (245, 196)]))
    p += box(246, 156, 190, 80, "key", t["compare"])
    p.append(arrow([(436, 196), (471, 196)]))
    p += box(472, 156, 100, 80, "ok", t["agree"])
    p.append(arrow([(341, 236), (341, 271)]))
    p += box(246, 272, 190, 72, "warn", t["mismatch"])
    p.append(arrow([(246, 308), (125, 308), (125, 237)], dashed=True))
    p.append(note(185, 308, t["again"], on_panel=True))
    p += panel(612, 8, 492, 352, t["phase2"])
    p += box(632, 56, 170, 64, "box", t["docs"])
    p.append(arrow([(802, 88), (837, 88)]))
    p += box(838, 56, 246, 64, "box", t["spec"])
    p.append(arrow([(961, 120), (961, 155)]))
    p.append(arrow([(572, 196), (631, 196)]))
    p += box(632, 156, 452, 80, "key", t["prove"])
    p.append(arrow([(694, 236), (694, 271)]))
    p.append(arrow([(856, 236), (856, 271)]))
    p += box(632, 272, 124, 72, "ok", t["holds"])
    p += box(788, 272, 136, 72, "warn", t["fails"])
    p.append(arrow([(924, 308), (955, 308)]))
    p += box(956, 272, 128, 72, "ok", t["fix"])
    # The fixed code starts again from phase 1, around the outside of the chart.
    p.append(arrow([(1020, 344), (1020, 382), (8, 382), (8, 88), (39, 88)], dashed=True, radius=12))
    p.append(note(560, 382, t["rerun"]))
    return frame(lang, "wide", 1116, 396, p)


page = Path(sys.argv[1])
s = page.read_text()
start, end = "<!-- flowchart:start (generated by site/flowchart.py; edit the labels there) -->", "<!-- flowchart:end -->"
block = start + "\n" + "\n".join(f(l) for l in ("zh", "en") for f in (wide, tall)) + "\n" + end
if start not in s:
    raise SystemExit("missing flowchart markers")
s = s[:s.index(start)] + block + s[s.index(end) + len(end):]
page.write_text(s)
