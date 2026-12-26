#!/usr/bin/env python3
"""Verify the one-time exact Sharp source-import whitespace record, against Git's index."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

PREFIX = "results/sharp-sparse-bases/"
RECORD = PREFIX + "scripts/immutable-source-whitespace.json"


def git(*args):
    return subprocess.check_output(["git", *args])


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def staged(path):
    return git("show", ":" + path)


def main():
    root = Path(git("rev-parse", "--show-toplevel").decode().strip())
    import os
    os.chdir(root)
    rec = json.loads(staged(RECORD))
    check = subprocess.run(["git", "diff", "--cached", "--check"], capture_output=True)
    assert check.returncode == rec["plain_check_exit"] == 2
    assert not check.stderr
    assert sha256(check.stdout) == rec["plain_check_report_sha256"]
    diagnostics = re.findall(r"^(results/[^:]+):(\d+): (.*)$", check.stdout.decode(), re.M)
    assert len(diagnostics) == rec["diagnostic_count"] == 169
    expected = []
    manifests = {}
    for basis, item in rec["pin_manifests"].items():
        data = staged(item["path"])
        assert sha256(data) == item["sha256"]
        manifests[basis] = {name: sha for sha, name in
                            (line.split("  ", 1) for line in data.decode().splitlines() if line)}
    assert len(rec["paths"]) == rec["path_count"] == 167
    for item in rec["paths"]:
        path = item["path"]
        assert path.startswith(PREFIX)
        rel = item["original_pin_path"]
        new_rel = path.removeprefix(PREFIX)
        expected_rel = "scripts/math53-original/" + rel if item["basis"] == "challenge" else rel
        assert new_rel == expected_rel
        basis = item["basis"]
        assert (basis == "proof" and rel.startswith("SharpSparseBases/")) or (
            basis == "challenge" and rel.startswith("ChallengeData/"))
        assert git("diff", "--cached", "--name-status", "--", path).decode().split("\t", 1)[0] == "A"
        data = staged(path)
        assert len(data) == item["bytes"]
        assert sha256(data) == item["sha256"] == manifests[basis][rel]
        lines = data.splitlines(keepends=True)
        for diagnostic in item["diagnostics"]:
            line = diagnostic["line"]
            kind = diagnostic["diagnostic"]
            assert 1 <= line <= len(lines)
            if kind == "new blank line at EOF.":
                assert all(not tail.strip() for tail in lines[line - 1:])
            elif kind == "trailing whitespace.":
                assert lines[line - 1].rstrip(b"\r\n").endswith((b" ", b"\t"))
            else:
                raise AssertionError(kind)
            expected.append((path, str(line), kind))
    assert sorted(diagnostics) == sorted(expected)
    print("Plain whitespace check failed only on 169 exact recorded diagnostics in 167 pinned source additions.")
    print("No exception is granted for any new or modified content, or any other path.")


if __name__ == "__main__":
    main()
