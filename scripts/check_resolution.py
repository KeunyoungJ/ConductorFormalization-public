"""Build the Resolution Lean modules used by the geometry checks."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:(?:public|private|meta) )*import (Hironaka(?:\.[\w]+)+)", re.M)
MODULES = (
    "Hironaka.Scheme.BlowUp.CoordinateSubspace.Smooth",
    "Hironaka.Scheme.BlowUp.Glue.GlobalCharts",
)


def read_closure(upstream):
    modules = {}
    pending = list(MODULES)
    while pending:
        module = pending.pop()
        if module in modules:
            continue
        path = Path(*module.split(".")).with_suffix(".lean")
        dependencies = set(IMPORT.findall((upstream / path).read_text()))
        modules[module] = (path, dependencies)
        pending.extend(dependencies)
    return modules


def check(upstream, jobs):
    modules = read_closure(upstream)
    with TemporaryDirectory(prefix="resolution-check-", dir=ROOT / ".lake") as directory:
        work = Path(directory)
        library = work / "lib"
        for path, _ in modules.values():
            target = work / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(upstream / path, target)
        subprocess.run(
            ["git", "apply", "--no-index", ROOT / "hironaka-4.36.patch"],
            cwd=work,
            check=True,
        )
        env = os.environ.copy()
        env["LEAN_PATH"] = str(library) + os.pathsep + env["LEAN_PATH"]

        def compile_module(module):
            path, _ = modules[module]
            olean = (library / path).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                ["lean", f"--root={work}", "-o", olean, work / path],
                env=env,
                check=True,
            )

        built = set()
        with ThreadPoolExecutor(max_workers=jobs) as executor:
            while len(built) < len(modules):
                ready = sorted(
                    module
                    for module, (_, dependencies) in modules.items()
                    if module not in built and dependencies <= built
                )
                if not ready:
                    raise RuntimeError("Resolution Lean imports contain a cycle")
                list(executor.map(compile_module, ready))
                built.update(ready)

        print(f"Built {len(built)} Resolution Lean modules.", flush=True)
        subprocess.run(
            ["lean", "--root=Lean", "Lean/ResolutionChecks.lean"],
            cwd=ROOT,
            env=env,
            check=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="source at resolutionorg/hironaka commit 044d89c9")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if "LEAN_PATH" not in os.environ:
        parser.error("Run with lake env after building Conductor.")
    check(args.source.resolve(), args.jobs)
