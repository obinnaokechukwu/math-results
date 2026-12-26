#!/usr/bin/env python3
"""Emit the exact integrated named-axiom audit to stdout."""
from pathlib import Path
roots = Path(__file__).with_name("audit-roots.txt").read_text(encoding="utf-8").splitlines()
assert len(roots) == len(set(roots)) == 15486
print("import Solution\n")
for name in roots:
    print("#print axioms " + name)
