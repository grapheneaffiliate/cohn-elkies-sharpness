"""Audit every project theorem and selected transitive proof dependencies."""

from pathlib import Path
from collections import Counter
import subprocess
import ledger
from dependencies import require

PREFIX = "Sharpness.Packing."
AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
EDGES = {
    "Extension.Intermediate.classification": [
        "Extension.Intermediate.value",
        "Extension.common_witness",
        "Extension.schwartz_minimum",
        "ratio_scale",
        "density_attained",
        "MagicBridge.raw_eight",
        "MagicBridge.raw_twenty_four",
        "Extension.Test.bound",
        "classification",
    ],
    "theorem_8_and_24": [
        "classification",
        "Extension.broad_classification",
        "Stability.equality_iff_inside",
        "sharp_pair_iff",
        "sharp_pair_exists",
        "two_packing_witnesses",
        "Stability.inside_maximizer",
        "Extension.Test.bound",
        "Extension.attained",
        "Rigidity.counterexample",
        "model_witnesses",
    ],
    "classification_complete": [
        "Audit.full_statement",
        "Stability.model_in_hull",
        "sharp_configurations",
        "equality_iff_finite",
        "strict_gap_iff",
    ],
    "full_classification": ["classification", "Rigidity.VagueSupport.rigid"],
    "Extension.broad_classification": [
        "classification",
        "Extension.minimum",
        "Extension.attained",
        "Extension.mean_test",
        "Extension.product_test",
        "Extension.smoothed_bound",
    ],
    "Extension.arbitrary_ratio": ["Extension.attained"],
    "Stability.equality_iff_inside": [
        "Stability.inside_maximizer",
        "Stability.one_orientation",
        "Stability.transfer_sample",
        "Stability.Inside.patches",
    ],
    "centered_stability": ["Stability.finite_stability"],
    "independent_bound": [
        "cutoff_value",
        "cutoff_strict",
        "finite_strict",
        "strict_large",
        "Li.sixteen_strict",
    ],
    "classification": [
        "cohn_elkies",
        "Window.necessary",
        "MagicBridge.sharp",
        "MagicBridge.raw_eight",
        "MagicBridge.raw_twenty_four",
        "Window.gaussian_pair",
        "Periodic.Dilation.analytic_alternative",
        "Periodic.Circle.scene_of_equality",
        "Periodic.ambient_of_equality",
        "equality_regular",
        "Horizon.Crystal.period_lattice",
        "Sharpness.radial_mesh",
    ],
    "Sharpness.radial_equality": ["Sharpness.radial_density"],
    "Sharpness.zero_threshold_control": [
        "Sharpness.no_constant_density",
        "Sharpness.positiveCount_constant",
    ],
}


def full(key):
    return key if key.startswith("Sharpness.") else PREFIX + key


def coverage(expected, counts, reached):
    require(set(counts) == set(expected), "Missing or unexpected proof modules")
    require(
        Counter(counts) == Counter({m: reached[m] for m in expected}),
        "Theorem inventory differs from the traversal",
    )


def read(path, modules):
    graph, owners, axioms = {}, {}, set()
    visited = None
    counts, reached, shared, renamed = {}, Counter(), {}, []
    with Path(path).open(encoding="utf-8") as fin:
        for line in fin:
            if line.startswith(("'traceModuleOf' depends on axioms:", "'main' depends on axioms:")):
                continue
            row = line.rstrip("\n").split("\t")
            require(visited is None, "Late line in term report")
            if row[0] == "RENAME":
                require(
                    len(row) == 4 and row[1] == "SpherePacking.Dim24.Ineq2PsiSnum.powZ.eq_def",
                    "Unexpected alternate proof",
                )
                renamed.append(set(row[2:]))
                continue
            if row[0] == "SHARED":
                require(
                    len(row) == 4 and row[1] != row[3] and (row[1], row[2]) not in shared,
                    "Invalid repeated declaration",
                )
                shared[row[1], row[2]] = row[3]
                continue
            if row[0] == "MODULE":
                require(
                    len(row) == 3 and row[1] not in counts and int(row[2]) >= 0, "Bad module entry"
                )
                counts[row[1]] = int(row[2])
                continue
            if row[0] == "VISITED":
                require(len(row) == 2, "Invalid term trailer")
                visited = int(row[1])
                continue
            require(
                len(row) >= 3 and row[0] in ("TH", "DC", "AX"),
                "Malformed proof record " + line[:200],
            )
            tag, owner, name, *deps = row
            require(
                name not in graph and owner != "(unknown)", "Unknown or repeated constant " + name
            )
            graph[name] = deps
            owners[name] = owner
            if tag in ("TH", "AX"):
                reached[owner] += 1
            if tag == "AX":
                axioms.add(name)
    require(len(graph) == visited, "Incomplete proof records")
    prefix = "_private.SpherePacking.Dim24.Inequalities.Ineq2."
    suffix = ".0.SpherePacking.Dim24.Ineq2PsiSnum.powZ.match_1.splitter"
    splitters = {
        prefix + x + suffix
        for x in ("GeOnePsiSnumCert.SumRange", "GeOne.Ineq2PsiSnum.PsiSnumCoeffs.Cert")
    }
    require(
        renamed == [splitters] and splitters <= set(graph),
        "Missing or changed private helper comparison",
    )
    for (source, name), owner in shared.items():
        require(
            source in modules and owners.get(name) == owner, "Unaccounted repeated theorem " + name
        )
        reached[source] += 1
    coverage(modules, counts, reached)
    print(
        "PASS repeated theorem entries",
        len(shared),
        "validated private renamings",
        len(renamed),
        flush=True,
    )
    print(
        "PASS theorem traversal",
        sum(counts.values()),
        "theorem declarations in",
        len(modules),
        "local modules",
        flush=True,
    )
    return graph, owners, axioms


def check_axioms(axioms):
    require(axioms == AXIOMS, "Axiom set mismatch " + repr(axioms))


def closure(graph, key, children):
    todo = [full(key)]
    seen = set()
    while todo:
        node = todo.pop()
        if node in seen:
            continue
        require(node in graph, "Missing constant " + node)
        seen.add(node)
        todo.extend(graph[node])
    for target in children:
        require(full(target) in seen, "Missing dependency " + full(target) + " of " + full(key))
    return seen


def audit(path, modules, project):
    graph, owners, axioms = read(path, modules)
    check_axioms(axioms)
    ledger.verify(project, graph)
    for fn, args in (
        (coverage, ({"sample"}, {}, Counter())),
        (coverage, ({"sample"}, {"sample": 1}, Counter())),
        (check_axioms, (axioms | {"testOnly"},)),
        (closure, ({full("root"): []}, "root", ["missing"])),
    ):
        try:
            fn(*args)
        except RuntimeError as e:
            require(
                str(e).startswith(
                    (
                        "Axiom set mismatch",
                        "Missing dependency",
                        "Missing or unexpected",
                        "Theorem inventory differs",
                    )
                ),
                str(e),
            )
        else:
            raise RuntimeError("Proof term mutation accepted")
    print("REJECT omitted module or theorem, fourth axiom and missing dependency", flush=True)
    for key, children in EDGES.items():
        seen = closure(graph, key, children)
        check_axioms(axioms & seen)
        print(
            "TERMS",
            full(key),
            len(seen),
            "constants",
            len({owners[n] for n in seen}),
            "source modules including dependencies",
            flush=True,
        )
    print(
        "PASS transitive proof terms", len(graph), "constants, axioms", *sorted(axioms), flush=True
    )


def verify(project, scratch, env):
    out = scratch / "proof-terms.tsv"
    modules = {
        ".".join(f.relative_to(project / "Lean").with_suffix("").parts)
        for f in (project / "Lean").rglob("*.lean")
    }
    inventory = scratch / "modules.txt"
    inventory.write_text("".join(m + "\n" for m in sorted(modules)))
    cmd = ["lean", "--run", "Lean/ProofTrail.lean", str(inventory), *map(full, EDGES)]
    with out.open("w") as fout:
        subprocess.run(cmd, cwd=project, check=True, env=env, stdout=fout)
    audit(out, modules, project)
