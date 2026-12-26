#!/usr/bin/env python3
"""Build a source-only standalone Challenge from exact prior math53 input pins."""
import argparse
import hashlib
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser()
parser.add_argument("source", type=Path)
parser.add_argument("destination", type=Path)
args = parser.parse_args()
root = args.source.resolve()
outdir = args.destination.resolve()
assert not outdir.exists()
pinfile = root / "scripts/runtime-comparator/math53-accepted-challenge.sha256"
sha = lambda b: hashlib.sha256(b).hexdigest()
pins = {n: h for h, n in (line.split("  ", 1) for line in pinfile.read_text().splitlines())}
assert len(pins) == 135
for path, expected in pins.items():
    fixture = root / "scripts/math53-original" / path if path == "Challenge.lean" or path.startswith("ChallengeData/") else root / path
    assert sha(fixture.read_bytes()) == expected, path

files = {f.stem: f for f in (root / "scripts/math53-original/ChallengeData").glob("*.lean")}
import_re = re.compile(r"^(?:(public|private) )?import( all)? (\S+)$")
declaration_re = re.compile(r"^(?:(?:noncomputable|private|protected|public) )*(?:def|abbrev|theorem|lemma|structure|class|instance|inductive|opaque|axiom)\b")
joinable_re = re.compile(r"^(?:noncomputable\s+)?(?:def|abbrev|theorem|lemma)\b")
layout_sensitive_re = re.compile(r"\b(?:let|do|match|where|calc|by)\b")
order, visited, stack, stock = [], set(), set(), {}

def visit(name):
    if name in visited:
        return
    assert name not in stack, "dependency cycle"
    stack.add(name)
    for line in files[name].read_text().splitlines():
        match = import_re.match(line)
        if not match:
            continue
        dep = match[3]
        if dep.startswith("ChallengeData."):
            visit(dep.split(".")[1])
        else:
            assert dep.startswith("Mathlib.") and not match[2]
            stock[dep] = "public import" if match[1] == "public" or stock.get(dep) == "public import" else "import"
    stack.remove(name)
    visited.add(name)
    order.append(name)

for line in (root / "scripts/math53-original/Challenge.lean").read_text().splitlines():
    match = import_re.match(line)
    if match:
        assert match[3].startswith("ChallengeData.")
        visit(match[3].split(".")[1])
assert len(order) == len(files) == 133
output = ["module"] + [f"{mode} {name}" for name, mode in stock.items()]
assert len(stock) == 33
blocks = []
declaration_count = 0

def whitespace_normalized(text):
    return re.sub(r"\s+", " ", text).strip()

for name in order:
    file = files[name]
    original = file.read_text().splitlines()
    lines = [line for line in original if line.strip() and line != "module" and not import_re.match(line)]
    assert lines[0] in ("@[expose] public section", "public section")
    declarations = sum(bool(declaration_re.match(line)) for line in lines)
    if declarations == 0:
        # No exported declarations: these are import/scope-only shells.
        assert all(line.startswith((" ", "\t", "@[expose] public section", "public section",
                                    "open ", "namespace ", "end ", "variable ",
                                    "universe ", "section")) or line == "end"
                   for line in lines), name
        blocks.append({"module": name, "source_sha256": sha(file.read_bytes()), "scope_only": True})
        continue
    declaration_count += declarations
    compact, i = [], 0
    while i < len(lines):
        line = lines[i]
        # Join only a declaration's ordinary signature prefix until its first
        # assignment, preserving all tokens and layout-sensitive constructs.
        if joinable_re.match(line) and ":=" not in line and not layout_sensitive_re.search(line):
            j = i + 1
            while j < len(lines) and lines[j].startswith(" ") and ":=" not in lines[j] and not layout_sensitive_re.search(lines[j]):
                j += 1
            if (j < len(lines) and lines[j].startswith(" ") and ":=" in lines[j]
                    and not re.search(r"\b(?:let|do|match|where|calc)\b", lines[j].split(":=", 1)[0])):
                line = " ".join(part.strip() for part in lines[i:j+1])
                i = j
        if line.rstrip().endswith(":= by") and i + 1 < len(lines) and lines[i+1].strip() == "sorry":
            line += " sorry"
            i += 1
        # Continuations of a variable binder list are explicit nested expressions.
        if line.startswith("variable ") and not layout_sensitive_re.search(line):
            j = i + 1
            while j < len(lines) and lines[j].startswith(" ") and not layout_sensitive_re.search(lines[j]):
                j += 1
            if j > i + 1:
                line = " ".join(part.strip() for part in lines[i:j])
                i = j - 1
        compact.append(line)
        i += 1
    assert whitespace_normalized("\n".join(lines)) == whitespace_normalized("\n".join(compact)), name
    first = len(output) + 1
    output.extend(compact)
    output.append("end")  # Explicitly close the original module's public section.
    blocks.append({"module": name, "source_sha256": sha(file.read_bytes()), "scope_only": False,
                   "declarations": declarations, "start_line": first, "end_line": len(output),
                   "body_nonwhitespace_tokens_sha256": sha(whitespace_normalized("\n".join(compact)).encode())})
assert declaration_count == 196
text = "\n".join(output) + "\n"
assert len(output) <= 1000 and len(text.encode()) <= 102400
assert len(re.findall(r"\bsorry\b", text)) == 53
assert not re.search(r"\badmit\b|^\s*(?:private |public )?axiom\s", text, re.M)
outdir.mkdir()
(outdir / "Challenge.lean").write_text(text)
(outdir / "source-provenance.json").write_text(json.dumps({
    "status": "SOURCE_ONLY_NOT_ELABORATED",
    "original_math53_manifest_sha256": sha(pinfile.read_bytes()),
    "original_challenge_sha256": sha((root / "scripts/math53-original/Challenge.lean").read_bytes()),
    "stock_imports": stock, "topological_order": order, "blocks": blocks,
    "declaration_count": declaration_count, "intentional_holes": 53,
    "lines": len(output), "bytes": len(text.encode()), "sha256": sha(text.encode()),
    "scope": "Exact source token content of all 66 declaration-bearing bodies; 67 import/scope-only shells omitted. Explicit section closures and whitespace compression only. No native or Comparator result claimed."
}, indent=2) + "\n")
print("SOURCE_ONLY", len(output), len(text.encode()), sha(text.encode()))
