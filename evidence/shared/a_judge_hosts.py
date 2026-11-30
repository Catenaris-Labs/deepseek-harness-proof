"""Provide the exact two Host source trees without cleaning another run's evidence."""
import runpy
from pathlib import Path

from host_baseline import ROOT, UPSTREAM, check_checkout, git, pinned_revision


def judge_hosts(directory):
    recording = runpy.run_path(str(ROOT / "evidence/shared/check-recorded-cases.py"))
    revision = pinned_revision(False)
    cache = recording["host_cache"]()
    stamp = cache / (revision + ".stamp") if cache else None
    if stamp and stamp.is_file():
        # The recording process may temporarily switch the checkout to a historical revision.
        recording["lock"](cache / (revision + ".lock"))
    if stamp and stamp.is_file() and stamp.read_text() == recording["build_key"](revision):
        host = cache / revision
        # The batch certificate copies this exact test into the cached checkout.
        # A previous completed recording leaves it there for the next run.
        extra = set(git(host, "ls-files", "--others", "--exclude-standard", "--", "packages", "vendor").splitlines())
        writer = "packages/core/agent-loop/tests/certificate-batch.mjs"
        if writer in extra and (host / writer).read_bytes() == (ROOT / "evidence/shared/record-batch.mjs").read_bytes():
            extra.remove(writer)
        if (git(host, "rev-parse", "HEAD") != revision or
                git(host, "diff", "--name-only", "HEAD") or
                extra):
            raise ValueError(f"Original production sources differ from {revision} in {host}")
    else:
        host = Path(directory) / "built-host"
        recording["install_and_build"](host, revision)
        check_checkout(host, revision)
    yield False, "original-" + revision[:7], host
    patched = pinned_revision(True)
    check_checkout(UPSTREAM, patched)
    yield True, "patched-" + patched[:7], UPSTREAM
