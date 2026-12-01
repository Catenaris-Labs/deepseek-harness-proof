"""Check every unit's source and rule pins, and resolve every explicit Lean name on both baselines."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from host_baseline import ROOT, UPSTREAM, pinned_revision


def check_unit(directory, root, html, smh, patched):
    manifest = directory / 'trace.patched.json'
    if not patched or not manifest.exists():
        manifest = directory / 'trace.json'
    entries = json.loads(manifest.read_text())
    project = directory.relative_to(ROOT / 'evidence')
    rules = (Path('docs/history/gate/side-lookup.md') if directory.name == 'side-lookup'
             else Path('spec') / project.with_suffix('.md'))
    rule_path = 'proof/' + str(rules)
    line_count = len((ROOT / rules).read_text().splitlines())
    if not any(e['source']['path'] == rule_path and e['source']['lines'] == [1, line_count] for e in entries):
        raise ValueError(f'{manifest}: missing full rule document pin')
    for entry in entries:
        source = entry['source']['path']
        dest = root / source
        if dest.exists():
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        if source == rule_path:
            dest.symlink_to(ROOT / rules)
        elif patched:
            dest.symlink_to(UPSTREAM / source)
        else:
            dest.write_bytes(subprocess.check_output(
                ['git', 'show', f'{pinned_revision(False)}:{source}'], cwd=UPSTREAM))
    subprocess.run([smh, 'trace', 'check', manifest, '--root', root], check=True)
    models = ['--model', ROOT / 'lean/properties' / project]
    # A unit may name another unit's declarations (a shared recovery plan or card
    # projection); their package is read as a further model directory.
    own = 'Unit' + directory.name[4:].split('-')[0]
    for unit in sorted({name.split('.')[0] for entry in entries for name in entry['model']} - {own}):
        if re.fullmatch(r'Unit\d+', unit):
            models.extend(['--model', next((ROOT / 'lean/properties').glob(f'*/unit{unit[4:]}-*'))])
    if directory.name == 'unit4-args':
        models.extend(['--model', ROOT / 'evidence/shared/certificates/ToolIdentity.lean'])
    subprocess.run([smh, 'trace', 'view', manifest, '--root', root, *models,
                    '--rules', ROOT / rules, '--out', html], check=True)
    payload = re.search(r'<script id="data" type="application/json">(.*?)</script>',
                        html.read_text(), re.S)
    view = json.loads(payload[1])
    moved = 0
    if len(entries) != len(view['entries']):
        raise ValueError(f'{manifest}: missing rows in view')
    for entry, row in zip(entries, view['entries']):
        names = entry['model']
        resolved = {view['decls'][i]['full'] for i in row['decls']}
        if not names or set(names) != resolved or row['how'] != 'named':
            raise ValueError(f'{manifest}: {names} resolved to {resolved}')
        moved += row['source']['status'] == 'moved'
    return len(entries), moved


def main():
    smh = os.environ.get('SMH', str(ROOT.parent / 'semantic-modeling-harness/bin/smh'))
    with tempfile.TemporaryDirectory() as scratch:
        for patched in (False, True):
            label = 'patched' if patched else 'original'
            root = Path(scratch) / label
            count = moved = views = 0
            # Every unit that has a trace, in unit order, then the side check.
            units = sorted((d.parent for d in (ROOT / 'evidence').glob('*/unit*/trace.json')),
                           key=lambda d: int(d.name[4:].split('-')[0]))
            for directory in units + [next((ROOT / 'evidence').glob('*/side-lookup'))]:
                n, m = check_unit(directory, root, Path(scratch) / f'{label}-{directory.name}.html', smh, patched)
                count += n
                moved += m
                views += 1
            print(f'{label}: {count} pinned; MOVED {moved}, DRIFT 0, unresolved 0 ({views} views)')


if __name__ == '__main__':
    main()
