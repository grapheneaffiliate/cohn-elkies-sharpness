"""Supplementary exact calculations in isolated Python processes."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen
import zipfile

WHEELS = (
    (
        "mpmath",
        "1.3.0",
        "43/e3/7d92a15f894aa0c9c4b49b8ee9ac9850d6e63b03c9c32c0367a13ae62209",
        "a0b2b9fe80bbcd81a6647ff13108738cfb482d481d826cc0e02f5b35e5c88d2c",
    ),
    (
        "sympy",
        "1.14.0",
        "a2/09/77d55d46fd61b4a135c444fc97158ef34a095e5681d0a6c10b75bf356191",
        "e091cc3e99d2141a0ba2847328f5479b05d94a6635cb96148ccb3f34671bd8f5",
    ),
)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def dependencies(place):
    place.mkdir()
    for name, version, prefix, expected in WHEELS:
        url = f"https://files.pythonhosted.org/packages/{prefix}/{name}-{version}-py3-none-any.whl"
        for attempt in range(3):
            try:
                with urlopen(url, timeout=120) as stream:
                    content = stream.read()
                break
            except OSError:
                if attempt == 2:
                    raise
        require(hashlib.sha256(content).hexdigest() == expected, "Package digest for " + name)
        with zipfile.ZipFile(io.BytesIO(content)) as archive:
            files = [p for p in archive.namelist() if p.startswith(name + "/")]
            require(name + "/__init__.py" in files, "Missing package " + name)
            require(
                all(".." not in Path(p).parts and chr(92) not in p for p in files),
                "Invalid path in " + name,
            )
            archive.extractall(place, files)
        print("PIN", name, version, expected, flush=True)


PREP = """import runpy,sys
base, check, script, *args = sys.argv[1:]
sys.path[:0] = [base, check]
sys.argv = [script, *args]
runpy.run_path(script, run_name='__main__')
"""


REJECTIONS = {
    "check_mellin.py": ("REJECT raised strip coefficient",),
    "lattice_witnesses.py": (
        "REJECT d=8 rank",
        "REJECT d=24 ones",
        "REJECT d=24 even norm",
    ),
    "level4_dual.py": ("controls rejected ['J', 'K', 'truncation', 'symmetry', 'tail']",),
    "verify_bridge.py": (
        "PASS rejected moment multiplier",
        "PASS rejected Fourier pair",
        "PASS rejected gap",
    ),
    "verify_density.py": (
        "PASS rejected altered residual sign",
        "PASS rejected altered cosine mode violates first moment",
        "PASS rejected wrong angle quadrant",
        "PASS rejected increased zero density",
    ),
    "verify_jets.py": ("PASS rejected deleted derivative block at k=24",),
    "verify_laguerre.py": (
        "PASS rejected nonpositive weight",
        "PASS rejected missing or repeated node",
        "PASS rejected wrong gamma moment",
    ),
    "verify_li.py": (
        "REJECT d=3 increased objective",
        "REJECT d=4 increased objective",
    ),
    "verify_low.py": ("PASS rejected dimension-four upper-bound mutation",),
    "verify_mellin.py": (
        "PASS rejected altered tail denominator",
        "PASS rejected altered normalization",
    ),
    "verify_periodicity.py": (
        "PASS reject balance",
        "PASS reject missing odd coset",
        "PASS reject contact",
    ),
    "verify_phase.py": (
        "PASS genuine 5D integer phase witness at 5/8, 3 rejected mutations, orthogonal boundary",
    ),
    "verify_terminal.py": (
        "PASS rejected center log",
        "PASS rejected quasimodular correction",
        "PASS rejected elimination",
        "PASS rejected exceptional witness",
    ),
    "verify_uniform.py": ("PASS rejected corrupted index bound",),
    "verify_uv.py": (
        "REJECT baseline symmetry, even prefix, origin, forbidden powers, odd sign, small perturbation",
    ),
}


def controls(name, report):
    for marker in REJECTIONS[name]:
        require(
            report.count(marker) == 1, "Missing or duplicated control in " + name + " " + marker
        )


def execute(src, place, threads):
    dependencies(place)
    paths = sorted(src.glob("*.py"))
    require(
        len(paths) == 15 and {p.name for p in paths} == set(REJECTIONS),
        "Arithmetic checker inventory",
    )
    try:
        controls("check_mellin.py", "PASS")
    except RuntimeError as e:
        require("Missing or duplicated control" in str(e), str(e))
        print("REJECT omitted arithmetic control", flush=True)
    else:
        raise RuntimeError("Accepted omitted arithmetic control")

    def run(file):
        cmd = [sys.executable, "-IBS", "-c", PREP, str(place), str(src), str(file)]

        def compute(*args):
            return subprocess.run(
                cmd + list(args),
                cwd=src,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )

        p = compute()
        require(p.returncode == 0 and "PASS" in p.stdout, file.name + "\n" + p.stdout)
        report = p.stdout
        if file.name == "check_mellin.py":
            m = compute("--alter")
            require(m.returncode == 1 and "AssertionError: (48, 12, 2)" in m.stdout, m.stdout)
            report += "REJECT raised strip coefficient\n"
        controls(file.name, report)
        return file.name, report

    with ThreadPoolExecutor(max_workers=threads) as pool:
        for name, report in pool.map(run, paths):
            print("CHECK", name, flush=True)
            print(report.strip(), flush=True)
    print("PASS 15 arithmetic scripts and 42 mutation controls", flush=True)
