"""Source import graph, logical declarations, reporting sites and locked files."""

import sys

from pathlib import Path
from hashlib import sha256
import re

if not __debug__ or sys.argv[1:] not in ([], ["--alter"]):
    raise RuntimeError("Expected enabled assertions and an optional --alter")
alter = bool(sys.argv[1:])

src = Path("Lean")
raw = {
    str(f.relative_to(src).with_suffix("")).replace("/", "."): f.read_text()
    for f in src.rglob("*.lean")
}
assert all(not f.is_symlink() for f in src.rglob("*"))
graph = {
    m: set(re.findall(r"^(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)", s, re.M))
    for m, s in raw.items()
}
ext = {m for mods in graph.values() for m in mods if m not in graph}
assert {x.split(".")[0] for x in ext} <= {"Mathlib", "Batteries", "Lean", "Std", "Init"}, sorted(
    {x.split(".")[0] for x in ext}
)


def closure(root, omit=None):
    seen = set()
    q = [root]
    while q:
        n = q.pop()
        if n in seen or n not in graph or n == omit:
            continue
        seen.add(n)
        q.extend(graph[n])
    return seen


visible = closure("AllProofs", "LowW3" if alter else None)
assert visible == set(raw), "incomplete import closure"
for root in (
    "AllProofs",
    "SharpPair",
    "EightAndTwentyFour",
    "ExpExclude",
    "Proposed",
    "CutoffAndPatches",
):
    nodes = closure(root)
    print(
        root,
        len(nodes),
        "locally imported modules, port",
        sum(n.startswith("SpherePacking.") for n in nodes),
    )
assert "ProofTrail" not in closure("SharpPair")
assert not any(n.startswith("SpherePacking.") for n in closure("ExpExclude"))
assert closure("AllProofs", "LowW3") != set(raw)
assert all(
    not re.search(
        r"\b(?:axiom|sorryAx|sorry|admit|native_decide|unsafe|implemented_by|propextAx|reduceBool|run_cmd|run_elab|extern|noncomputable\s+opaque|ofReduceNat|ofReduceBool|setEnv|Kernel\.addDecl|skipKernelTC)\b",
        s,
    )
    for s in raw.values()
)
assert all(not set(s) & set(map(chr, range(0x202A, 0x202F))) for s in raw.values())
reports = sum(
    len(re.findall(r"^#print axioms ", s, re.M))
    for m, s in raw.items()
    if not m.startswith("SpherePacking.")
)
print("external imports", len(ext), "non-port axiom report sites", reports)
assert len(raw) == 1639 and reports == 2493
# Verify only proof files, public manifest, verification code, paper and metadata except audit records.
locks = {line[66:]: line[:64] for line in Path("SOURCE.sha256").read_text().splitlines()}
for key, expected in locks.items():
    if key.startswith("audit/") or key == "README.md":
        continue
    assert sha256(Path(key).read_bytes()).hexdigest() == expected
assert all(
    f.as_posix() in locks
    for path in ("Lean", "paper", "checks", "scripts")
    for f in Path(path).rglob("*")
    if f.is_file()
)
print("PASS independent static", flush=True)
