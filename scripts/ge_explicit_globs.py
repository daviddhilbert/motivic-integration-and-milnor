#!/usr/bin/env python3
"""Local workaround: give the generalized-Euler libraries explicit module lists.

special-transformations (required by
diamond-integral) and generalized-Euler both have libraries named Section3, Section4 and
Section5. A generalized-Euler library such as Section3 has the root module Section3, so Lake
counts every module whose name starts with "Section3." as buildable by it, including the
modules of special-transformations, and an import of such a module then fails. This script
rewrites the lakefiles of the generalized-Euler packages in a packages folder so that each
library lists its own modules (as special-transformations already does); no Lean file changes.

Usage: python3 scripts/ge_explicit_globs.py "section 4/.lake/packages"
"""
import re
import sys
from pathlib import Path

D = Path(sys.argv[1])
for s in (3, 4, 5):
    root = D / f"generalized_euler_section{s}" / f"section {s}"
    lf = root / "lakefile.toml"
    t = lf.read_text()
    if 'roots = []' in t:
        print(f"section {s}: already explicit")
        continue
    mods = sorted('.'.join(f.relative_to(root).with_suffix('').parts)
                  for f in (root / f"Section{s}").rglob('*.lean'))
    globs = ', '.join(f'"{m}"' for m in [f"Section{s}"] + mods)
    new = f'[[lean_lib]]\nname = "Section{s}"\nroots = []\nglobs = [{globs}]\n'
    t2 = re.sub(r'\[\[lean_lib\]\]\nname = "Section%d"\n' % s, new, t)
    if t2 == t:
        raise SystemExit(f"section {s}: library declaration not found")
    lf.write_text(t2)
    print(f"section {s}: {len(mods)} modules listed")
