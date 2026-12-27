"""Replay the source audit's independent falsification probes, including bad inputs."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

from dependencies import require

CASES = {
    "cyclic": "cyclic signed word",
    "geometric": "Golay parity bit",
    "li": "reduced orbit mass",
    "mellin": "inflated Mellin radius",
    "modular": "negative reverse shell",
    "patch": "removed patch buffer",
    "sos": "altered Laguerre coefficient",
    "static": "incomplete import closure",
    "window": "raised clamped rate",
}


def execute(root, jobs):
    root = Path(root).resolve()
    source = root / "checks" / "probes"
    require(
        {p.name for p in source.glob("*.py")} == {n + "_probe.py" for n in CASES},
        "Changed independent probe inventory",
    )

    def run(name):
        command = [sys.executable, "-IBS", str(source / (name + "_probe.py"))]

        def trial(*options):
            return subprocess.run(
                command + list(options),
                cwd=root,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )

        ok = trial()
        require(
            ok.returncode == 0 and ok.stdout.endswith("PASS independent " + name + "\n"),
            name + " failed\n" + ok.stdout,
        )
        bad = trial("--alter")
        require(
            bad.returncode == 1
            and "PASS independent" not in bad.stdout
            and bad.stdout.endswith("AssertionError: " + CASES[name] + "\n"),
            name + " control did not fail at its assigned check\n" + bad.stdout,
        )
        return ok.stdout + "REJECT independent " + CASES[name]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for lines in pool.map(run, CASES):
            print(lines, flush=True)
    print("PASS", len(CASES), "independent probes and", len(CASES), "mutations", flush=True)
