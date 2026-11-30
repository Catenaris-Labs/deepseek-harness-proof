"""Resolve and check the two Git revisions used for Host comparisons."""
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]
UPSTREAM = ROOT / "upstream"


def git(directory, *args):
    return subprocess.check_output(["git", *args], cwd=directory, text=True).strip()


def pinned_revision(patched):
    if not patched:
        return (ROOT / "evidence/baseline/original.rev").read_text().strip()
    entry = git(ROOT, "ls-files", "--stage", "--", "upstream").split()
    if len(entry) != 4 or entry[0] != "160000" or entry[2:] != ["0", "upstream"]:
        raise ValueError("Expected a resolved upstream submodule gitlink in the proof index")
    return entry[1]


def check_checkout(directory, revision, patch=None):
    """The checkout is at `revision` with no source changes, or with exactly the reverse of `patch` applied."""
    if Path(git(directory, "rev-parse", "--show-toplevel")).resolve() != directory.resolve():
        raise ValueError(f"Missing Git checkout in {directory}. Run git submodule update --init -- upstream")
    if git(directory, "rev-parse", "HEAD") != revision:
        raise ValueError(f"Expected {revision} in {directory}")
    if patch is not None:
        if git(directory, "status", "--porcelain", "--untracked-files=all").strip() and \
                subprocess.run(["git", "apply", "--check", patch], cwd=directory).returncode == 0:
            changed = set(git(directory, "diff", "--name-only").split())
            expected = {line[6:] for line in Path(patch).read_text().splitlines() if line.startswith("+++ b/")}
            untracked = git(directory, "status", "--porcelain", "--untracked-files=all").split("\n")
            if changed == expected and not any(row.startswith("??") for row in untracked):
                return
        raise ValueError(f"Expected exactly {patch} reversed in {directory}")
    dirty = git(directory, "status", "--porcelain", "--untracked-files=all", "--ignore-submodules=none")
    if dirty:
        raise ValueError(f"Unexpected source changes in {directory}:\n{dirty}")


if __name__ == "__main__":
    original, patched = pinned_revision(False), pinned_revision(True)
    check_checkout(UPSTREAM, patched)
    subprocess.run(["git", "merge-base", "--is-ancestor", original, patched], cwd=UPSTREAM, check=True)
    print(f"upstream/ matches submodule {patched}; original baseline {original} is its ancestor")
