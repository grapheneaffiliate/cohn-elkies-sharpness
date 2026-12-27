"""Check proof, data and paper references against the sources and traversed declarations."""

import hashlib
import json
from pathlib import Path
import re
from dependencies import require


def links(root, source, body):
    count = 0
    for link in re.findall(r"\[[^\]\n]+\]\(([^)\n]+)\)", body):
        if link.startswith("https://"):
            continue
        target = (source.parent / link).resolve()
        require(target.is_relative_to(root) and target.is_file(), "Missing local link " + link)
        count += 1
    return count


def verify(root, graph):
    root = Path(root).resolve()
    try:
        links(root, root / "README.md", "[lost](NO-SUCH-PROOF.lean)")
    except RuntimeError as e:
        require("Missing local link" in str(e), str(e))
    else:
        raise RuntimeError("Missing reference accepted")
    print("REJECT broken proof link", flush=True)
    total = 0
    for name in ("README.md", "THEOREMS.md", "audit/RUNS.md"):
        source = root / name
        n = links(root, source, source.read_text())
        require(n > 0, "No links in " + name)
        total += n
    record = (root / "audit/RUNS.md").read_text()
    sources = {p.relative_to(root / "Lean").as_posix() for p in (root / "Lean").rglob("*.lean")}
    short = {Path(f).name for f in sources}
    require(len(short) > 700, "Incomplete source inventory")
    for p in (root / "checks" / "tables").glob("*.txt"):
        require(hashlib.sha256(p.read_bytes()).hexdigest() in record, "Unrecorded table " + p.name)
    pins = json.loads((root / "lake-manifest.json").read_text())["packages"]
    rev = next(pin["rev"] for pin in pins if pin["name"] == "mathlib")
    require(rev in record, "Missing Mathlib revision")
    paper = "\n".join(f.read_text() for f in sorted((root / "paper").glob("*.tex")))
    require(rev in paper, "Mathlib pin missing in paper")
    remaining = set(re.findall(r"\\src\{([^{}]+)\}", paper))
    original = len(remaining)
    for label in list(remaining):
        if label == rev or label in sources or label in short:
            remaining.remove(label)
        elif (root / label).exists() or (root / "Lean" / label).exists():
            remaining.remove(label)
        elif label.endswith("*") or label == "Mirror":
            require(any(f.startswith(label.rstrip("*")) for f in short), "Missing family " + label)
            remaining.remove(label)
    for key in graph:
        if not remaining:
            break
        while True:
            remaining.discard(key)
            if "." not in key:
                break
            key = key.split(".", 1)[1]
    require(not remaining, "Unresolved paper source names " + str(sorted(remaining)))
    print(
        "PASS",
        total,
        "local links and",
        original,
        "distinct manuscript source references",
        flush=True,
    )
