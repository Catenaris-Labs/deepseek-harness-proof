"""Write and pin a unit's trace on the original and the patched sources.

Usage: python3 evidence/shared/pin-trace.py SPEC.json

SPEC.json names the unit's evidence directory, its rule file and a list of entries.
Each entry locates its span by content, so the same entry pins on both versions:
  {"semantics": "...", "path": "upstream path", "model": [Lean names],
   "section": "## Heading"}                    a Markdown section up to the next heading
                                               of the same or a higher level, or
   "from": "first line text", "to": "text"}    the first line containing `from` and the
                                               first later line containing `to`, or
   "from": ..., "before": "text"}              up to the line before the next one containing `before`, or
   "from": ..., "until": "line"}               up to the first line that equals `until` exactly.
The rule file is pinned in full. When a span's text differs between the versions,
`trace.patched.json` is written as well; otherwise it is removed.
"""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from host_baseline import ROOT, UPSTREAM, pinned_revision

SMH = ROOT.parent / "semantic-modeling-harness/bin/smh"


def locate(lines, entry):
    if "section" in entry:
        start = lines.index(entry["section"])
        level = len(entry["section"]) - len(entry["section"].lstrip("#"))
        end = next((i for i in range(start + 1, len(lines))
                    if lines[i].startswith("#") and len(lines[i]) - len(lines[i].lstrip("#")) <= level), len(lines))
        # Blank lines, rules and the next section's HTML anchor belong to no section.
        while end - 1 > start and (not lines[end - 1].strip() or lines[end - 1].startswith("<a id=")
                                   or set(lines[end - 1].strip()) == {"-"}):
            end -= 1
        return [start + 1, end]
    start = next(i for i, line in enumerate(lines) if entry["from"] in line)
    if "before" in entry:
        end = next(i for i in range(start + 1, len(lines)) if entry["before"] in lines[i]) - 1
        # The next declaration's doc comment and blank lines precede it.
        while end > start:
            text = lines[end].strip()
            if text.endswith("*/") and "/**" not in text:
                while end > start and not lines[end].strip().startswith("/**"):
                    end -= 1
                end -= 1
            elif not text or text == "/**" or text.startswith("/**"):
                end -= 1
            else:
                break
    elif "until" in entry:
        end = next(i for i in range(start, len(lines)) if lines[i] == entry["until"])
    else:
        end = next(i for i in range(start, len(lines)) if entry["to"] in lines[i])
    return [start + 1, end + 1]


def build(spec, read):
    rules = Path(spec["rules"])
    entries = []
    for entry in spec["entries"]:
        lines = read(entry["path"]).splitlines()
        entries.append({"semantics": entry["semantics"],
                        "source": {"path": entry["path"], "lines": locate(lines, entry)},
                        "model": entry["model"]})
    count = len((ROOT / rules).read_text().splitlines())
    entries.append({"semantics": spec.get("rulesSemantics", "rules snapshot"),
                    "source": {"path": "proof/" + str(rules), "lines": [1, count]},
                    "model": spec["rulesModel"]})
    return entries


def pin(manifest, entries, read):
    manifest.write_text(json.dumps(entries, indent=2, ensure_ascii=False) + "\n")
    with tempfile.TemporaryDirectory() as root:
        for entry in entries:
            path = entry["source"]["path"]
            dest = Path(root) / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            if path.startswith("proof/"):
                dest.write_text((ROOT / path[len("proof/"):]).read_text())
            else:
                dest.write_text(read(path))
        subprocess.run([SMH, "trace", "pin", manifest, "--root", root], check=True, stdout=subprocess.DEVNULL)
    return json.loads(manifest.read_text())


def main():
    spec_file = Path(sys.argv[1])
    spec = json.loads(spec_file.read_text())
    directory = ROOT / spec["unit"]
    original = pinned_revision(False)

    def read_original(path):
        return subprocess.check_output(["git", "-C", UPSTREAM, "show", f"{original}:{path}"], text=True)

    def read_patched(path):
        return (UPSTREAM / path).read_text()

    first = pin(directory / "trace.json", build(spec, read_original), read_original)
    patched_entries = build(spec, read_patched)
    patched = directory / "trace.patched.json"
    second = pin(patched, patched_entries, read_patched)
    if [e["source"]["sha256"] for e in first] == [e["source"]["sha256"] for e in second]:
        patched.unlink()
        print(f"{directory.name}: {len(first)} entries pinned; both versions identical")
    else:
        changed = sum(a["source"]["sha256"] != b["source"]["sha256"] for a, b in zip(first, second))
        print(f"{directory.name}: {len(first)} entries pinned; {changed} differ in the patched version")


if __name__ == "__main__":
    main()
