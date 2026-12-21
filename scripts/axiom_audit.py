#!/usr/bin/env python3
"""Axiom audit for the section packages.

Fails if any declaration of a section library depends on an axiom other than
propext, Classical.choice and Quot.sound (so `sorry` and `native_decide` are
caught too). Every constant of every module of the library is checked, not only
the headline theorems.

Usage, after `lake build MilnorSection2 MilnorSection3 MilnorSection4` in the
`section 4` folder (the build root), from the project folder:

    python3 scripts/axiom_audit.py "section 2" "section 3" "section 4"

For each package folder the root library is read from its lakefile.toml
(`defaultTargets`), and a small Lean file importing it is run with `lake lean`
in the build root, whose .lake/packages holds every dependency. `lake lean`
passes Lean the exact files of the imports; `lake env lean` would search the
library path, where two packages (special-transformations and generalized-Euler)
both have a top-level folder Section3, and find the wrong one.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED = ("propext", "Classical.choice", "Quot.sound")
BUILD_ROOT = Path(__file__).resolve().parent.parent / "section 4"

LEAN = r'''import Lean
import {lib}
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [{allowed}]
  let pfx : Name := `{lib}
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if pfx.isPrefixOf mod then
      modules := modules + 1
      for c in env.header.moduleData[i]!.constNames do
        checked := checked + 1
        for a in (← collectAxioms c) do
          unless allowed.contains a do
            bad := bad.push s!"{{c}} uses {{a}}"
  if modules == 0 then
    throwError "axiom audit: no modules found under {{pfx}}"
  unless bad.isEmpty do
    throwError "axiom audit failed for {{pfx}}:\n{{"\n".intercalate bad.toList}}"
  logInfo m!"axiom audit: {{checked}} declarations in {{modules}} modules under {{pfx}} use only {allowed_text}"
'''


def root_library(package: Path) -> str:
    text = (package / "lakefile.toml").read_text()
    m = re.search(r'defaultTargets\s*=\s*\[\s*"([^"]+)"', text)
    if not m:
        raise SystemExit(f"{package}: no defaultTargets in lakefile.toml")
    return m.group(1)


def audit(package: Path) -> bool:
    lib = root_library(package)
    source = LEAN.format(
        lib=lib,
        allowed=", ".join(f"``{a}" for a in ALLOWED),
        allowed_text=", ".join(ALLOWED),
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(source)
        path = f.name
    result = subprocess.run(["lake", "lean", path], cwd=BUILD_ROOT,
                            capture_output=True, text=True)
    Path(path).unlink(missing_ok=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    return result.returncode == 0


def main() -> None:
    packages = [Path(p) for p in sys.argv[1:]]
    if not packages:
        raise SystemExit(__doc__)
    failed = [str(p) for p in packages if not audit(p)]
    if failed:
        raise SystemExit("axiom audit failed in: " + ", ".join(failed))


if __name__ == "__main__":
    main()
