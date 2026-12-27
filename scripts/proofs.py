"""Source inventory, Lean elaboration, exact axiom reports and kernel replay."""

from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import os
from pathlib import Path
import re
import subprocess
from dependencies import require, check_dependencies

TOTAL_MODULES = 1639
TOTAL_REPORTS = 2493
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|axiom|admit|native_decide|implemented_by|unsafe|ofReduceBool|ofReduceNat|proof_wanted)\b"
)
AX = r"(?:propext|Classical[.]choice|Quot[.]sound)"
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \["
    + AX
    + r"(?:, "
    + AX
    + r")*\])$"
)
LOCATION = re.compile(r"^info: (Lean/[^\n:]+[.]lean):(\d+):\d+: (.+)$")
ROOTS = {
    "Sharpness.Packing.Extension.Intermediate.classification",
    "Sharpness.Packing.Extension.common_witness",
    "Sharpness.Packing.Extension.concrete_schwartz",
    "Sharpness.Packing.Extension.no_empty_class",
    "Sharpness.zero_threshold_control",
    "Sharpness.LowerDensity.nonconstant",
    "Sharpness.Packing.theorem_8_and_24",
    "Sharpness.Packing.sharp_pair_iff",
    "Sharpness.Packing.sharp_pair_exists",
    "Sharpness.Packing.two_packing_witnesses",
    "Sharpness.Packing.Stability.inside_maximizer",
    "Sharpness.Packing.Stability.actual_examples",
    "Sharpness.Packing.Stability.equality_iff_inside",
    "Sharpness.Packing.Stability.no_sixteen_inside",
    "Sharpness.Packing.Extension.broad_classification",
    "Sharpness.Packing.Extension.exact_test",
    "Sharpness.Packing.Extension.eight_test",
    "Sharpness.Packing.Extension.leech_test",
    "Sharpness.Packing.Extension.strict_sixteen",
    "Sharpness.Packing.Extension.arbitrary_ratio",
    "Sharpness.Packing.Extension.optimum_eq_lp",
    "Sharpness.Packing.Extension.minimum",
    "Sharpness.Packing.Extension.Test.bound",
    "Sharpness.Packing.classification_complete",
    "Sharpness.Packing.full_classification",
    "Sharpness.Packing.centered_stability",
    "Sharpness.Packing.independent_bound",
    "Sharpness.Packing.sharp_configurations",
    "Sharpness.Packing.equality_iff_finite",
    "Sharpness.Packing.Stability.finite_witness",
    "Sharpness.Packing.model_witnesses",
    "Sharpness.Packing.Stability.model_in_hull",
    "Sharpness.Packing.Audit.cannot_drop_periods",
    "Sharpness.Packing.Audit.full_statement",
    "Sharpness.Packing.Audit.no_extra_dimension",
}
PORTS = (
    (535, "eadf50ed1bb3c92dfcd956857ba9a322b834881a5f4abdc4e7e239fe22e5b091"),
    (275, "1085fbf364b069dadf5ed3c1ce10b5d60daee872690abb6cb1645799f5577bc5"),
)


def inventory(root):
    source = root / "Lean"
    ports = (root / "audit" / "port.txt").read_text().splitlines()
    require(len(set(ports)) == len(ports) == 810, "Port cardinality")
    i = 0
    for count, expected in PORTS:
        h = hashlib.sha256()
        for m in ports[i : i + count]:
            require(re.fullmatch(r"SpherePacking(?:[.]\w+)+", m), "Port entry")
            h.update(
                (m + "\n").encode()
                + (source / (m.replace(".", "/") + ".lean")).read_bytes()
                + b"\x00"
            )
        require(h.hexdigest() == expected, "Port digest")
        print("PORT", count, expected, flush=True)
        i += count
    imported = set(ports)
    modules, expected_reports = set(), {}
    for f in sorted(source.rglob("*.lean")):
        rel = f.relative_to(root).as_posix()
        m = ".".join(f.relative_to(source).with_suffix("").parts)
        require(m not in modules and re.fullmatch(r"[\w.]+", m), "Module path " + rel)
        modules.add(m)
        text = f.read_text()
        require(not FORBIDDEN.search(text), "Prohibited declaration or tactic in " + rel)
        if m.startswith("SpherePacking."):
            require(m in imported, "Unexpected external module " + m)
        else:
            count = 0
            for line, body in enumerate(text.splitlines(), 1):
                if body.startswith("#print axioms "):
                    key = body.split()[-1]
                    expected_reports[rel, line] = key
                    count += 1
            require(count > 0 and count == text.count("#print axioms "), "Axiom coverage " + rel)
    require(imported <= modules, "Missing port source")
    require(
        len(modules) == TOTAL_MODULES and len(expected_reports) == TOTAL_REPORTS,
        "Inventory changed",
    )
    print("PASS", len(modules), "modules,", len(expected_reports), "axiom report sites", flush=True)
    return modules, expected_reports


def check_record(line, expected):
    mt = LOCATION.fullmatch(line)
    require(mt is not None, "Unexpected diagnostic format " + line)
    pos = mt[1], int(mt[2])
    report = REPORT.fullmatch(mt[3])
    require(pos in expected and report is not None, "Unexpected axiom report " + line)
    name = report[1]
    short = expected[pos].removeprefix("_root_.")
    require(name == short or name.endswith("." + short), "Mismatched declaration " + line)
    return pos, name


def audit_builder(log, expected):
    observed, names = {}, set()
    for line in log.splitlines():
        if "depends on axioms:" not in line and "does not depend on any axioms" not in line:
            continue
        key, name = check_record(line, expected)
        require(key not in observed or observed[key] == line, "Inconsistent repeated report")
        if key not in observed:
            print(line, flush=True)
        observed[key] = line
        names.add(name)
    missing = set(expected) - set(observed)
    require(not missing, f"No report for {len(missing)} locations, e.g. {sorted(missing)[:4]}")
    require(ROOTS <= names, "Absent endpoint reports " + str(sorted(ROOTS - names)))
    print(
        "PASS",
        len(observed),
        "audited report sites, whitelist propext Classical.choice Quot.sound",
        flush=True,
    )


def check_kernel_coverage(group, records):
    require(
        set(records) == {"replaying " + m for m in group} and len(records) == len(group),
        "Incorrect kernel coverage\n" + "\n".join(records),
    )


def self_test(expected):
    sample = next(iter(expected))
    name = expected[sample]
    prefix = f"info: {sample[0]}:{sample[1]}:0: '{name}' depends on axioms: "
    check_record(prefix + "[propext, Classical.choice, Quot.sound]", expected)
    for bad in ("[propext, forbiddenAssumption]", "[sorryAx]"):
        try:
            check_record(prefix + bad, expected)
        except RuntimeError as err:
            require("Unexpected axiom report" in str(err), str(err))
        else:
            raise RuntimeError("Unsound axiom parser")
    require(FORBIDDEN.search("example : False := by admit") is not None, "Admission control")
    try:
        audit_builder("", expected)
    except RuntimeError as err:
        require("No report" in str(err), str(err))
    else:
        raise RuntimeError("Accepted missing reports")
    print("REJECT extra assumption, proof placeholder, admission and missing reports", flush=True)
    group = {"SharpPair", "Verified"}
    good = ["replaying SharpPair", "replaying Verified"]
    check_kernel_coverage(group, good)
    for broken in (good[:1], good + good[:1], good + ["replaying External"]):
        try:
            check_kernel_coverage(group, broken)
        except RuntimeError as err:
            require(str(err).startswith("Incorrect kernel coverage"), str(err))
        else:
            raise RuntimeError("Incomplete kernel log accepted")
    print("REJECT missing, repeated and unrequested kernel replay records", flush=True)


def build(project, modules, expected):
    objects = project / ".lake" / "build" / "lib" / "lean"
    require(
        not objects.exists() or not list(objects.rglob("*.olean")), "Local objects before build"
    )
    print("Running lake build", flush=True)
    lines, warns = [], 0
    with subprocess.Popen(
        ["lake", "build"],
        cwd=project,
        stderr=subprocess.STDOUT,
        stdout=subprocess.PIPE,
        text=True,
        bufsize=1,
    ) as job:
        for line in job.stdout:
            line = line.rstrip()
            if line.startswith("warning:"):
                warns += 1
            if (
                line.startswith("info: Lean/")
                or "depends on axioms:" in line
                or "does not depend on any axioms" in line
            ):
                lines.append(line)
            else:
                print(line, flush=True)
        require(job.wait() == 0, "lake build failed")
    log = "\n".join(lines)
    audit_builder(log, expected)
    built = {
        ".".join(f.relative_to(objects).with_suffix("").parts) for f in objects.rglob("*.olean")
    }
    require(modules == built, "Incorrect build coverage " + repr(sorted(modules ^ built)[:12]))
    check_dependencies(project)
    print("PASS lake build", len(built), "project objects,", warns, "warnings", flush=True)
    return objects


def environment(project, objects):
    path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True
    ).strip()
    paths = [Path(p).resolve() for p in path.split(os.pathsep) if p]
    require(objects.resolve() in paths, "Missing library search directory")
    result = dict(os.environ)
    result["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths)
    result["LEAN_NUM_THREADS"] = "1"
    return result


def kernel(project, modules, env, jobs):
    groups = []
    flat = []
    for prefix in ("SpherePacking", "Sharpness"):
        group = {m for m in modules if m == prefix or m.startswith(prefix + ".")}
        groups.append(([prefix], group))
    flat = sorted(modules - set().union(*(s for _, s in groups)))
    for offset in range(0, len(flat), 8):
        names = flat[offset : offset + 8]
        groups.append((names, set(names)))

    def replay(names, group):
        result = subprocess.run(
            ["leanchecker", "-v", *names],
            cwd=project,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        require(result.returncode == 0, "Kernel replay failed\n" + result.stdout)
        records = result.stdout.splitlines()
        check_kernel_coverage(group, records)
        return group

    seen = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = [pool.submit(replay, *g) for g in groups]
        for p in as_completed(pending):
            group = p.result()
            require(not seen & group, "Repeated kernel replay")
            seen.update(group)
            print("KERNEL", len(seen), "/", len(modules), min(group), flush=True)
    require(seen == modules, "Incomplete kernel coverage")
    print("PASS kernel replay", len(modules), "modules", flush=True)
