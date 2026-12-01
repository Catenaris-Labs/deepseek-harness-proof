"""Rebuild some Host packages' runtime bundles from their sources, then run a command.

A plugin installed from its package directory loads `lib/index.js`, the bundle the
workspace build makes in two steps: TypeScript emits `lib/types` (inlining `const enum`
members from referenced projects) and tsdown bundles each entry of `lib/types`. A suite on
the real Host executes a mutant of `src` only after both steps; this script repeats them
for the named packages with the workspace's own TypeScript, tsdown settings and decorator
plugin, and then replaces itself with COMMAND.

Usage: rebuild-packages.py UPSTREAM PACKAGE [PACKAGE ...] -- COMMAND [ARG ...]
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

# The workspace build's defaults (root `tsdown.config.ts`) under each package's own config,
# which names every bundle entry (`run-code`, `pipeline`, workers). The root config's
# workspace mode is not used: it skips every package below a `tmp` or `temp` directory.
CONFIG = """import {{ existsSync }} from 'node:fs'
import {{ pathToFileURL }} from 'node:url'
import {{ defineConfig }} from {tsdown!r}
import {{ decoratorPlugin }} from {plugin!r}
const base = {{ cwd: {cwd!r}, entry: ['lib/types/{{index,startup}}.js'], outDir: 'lib', format: ['esm'],
  platform: 'node', target: 'es2024', fixedExtension: false, dts: false, clean: false,
  plugins: [decoratorPlugin()] }}
let own = existsSync({own!r}) ? (await import(pathToFileURL({own!r}).href)).default : {{}}
if (typeof own === 'function') own = await own({{}})
export default defineConfig((Array.isArray(own) ? own : [own]).map(c => ({{ ...base, ...c, cwd: base.cwd }})))
"""


def rebuild(upstream, package, scratch):
    directory = upstream / package
    run = lambda args, check=True: subprocess.run(args, cwd=upstream, check=check, stdout=sys.stderr, stderr=sys.stderr)
    # A mutant may be ill-typed (an unused local, a narrowed comparison); TypeScript still
    # emits it, which is the behaviour the mutant is meant to have.
    (directory / "lib/types/index.js").unlink(missing_ok=True)
    # A package split into Host and client halves has a `tsconfig.json` that only references them.
    split = [name for name in ("tsconfig.host.json", "tsconfig.client.json") if (directory / name).is_file()]
    for name in split or ["tsconfig.json"]:
        run(["node", "node_modules/typescript/bin/tsc", "-p", str(directory / name), "--noEmitOnError", "false",
             "--outDir", str(directory / "lib/types"), "--tsBuildInfoFile", str(scratch / f"{name}.tsbuildinfo")],
            check=False)
    if not (directory / "lib/types/index.js").is_file():
        raise SystemExit(f"TypeScript emitted nothing for {package}")
    config = scratch / "tsdown.config.mjs"
    config.write_text(CONFIG.format(tsdown=str(upstream / "node_modules/tsdown/dist/index.mjs"),
                                    plugin=str(upstream / "packages/typert/generator/lib/types/tsdown-plugin.js"),
                                    cwd=str(directory), own=str(directory / "tsdown.config.ts")))
    run([str(upstream / "node_modules/.bin/tsdown"), "--config-loader", "native", "--config", str(config)])


def main():
    split = sys.argv.index("--")
    upstream, packages, command = Path(sys.argv[1]).resolve(), sys.argv[2:split], sys.argv[split + 1:]
    for package in packages:
        with tempfile.TemporaryDirectory(prefix="rebuild-") as scratch:
            rebuild(upstream, package, Path(scratch))
    os.execvp(command[0], command)


if __name__ == "__main__":
    main()
