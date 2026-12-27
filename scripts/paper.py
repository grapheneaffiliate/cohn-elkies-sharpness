"""Build the source manuscript twice without shell escape. Require reproducible bytes."""

from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import shutil
import sys
import tempfile

EPOCH = "1798329600"
BAD = r"(?i)undefined (?:references|citations)|(?:reference|citation) [^\n]+ undefined|rerun to get|multiply defined|overfull \\[hv]box|^! |missing character:|^LaTeX (?:Font )?Warning:|^package [\w-]+ warning:"
NAME = "classification"


def required(log):
    error = re.search(BAD, log, re.M)
    if error:
        raise RuntimeError("Manuscript warning " + log[error.start() : error.end() + 160])


def output_record(log, pages, size):
    # pdfTeX can wrap the summary at any character, including inside a word.
    compact = "".join(log.split())
    hits = re.findall(
        r'Outputwrittenon[^()]*?classification\.pdf"?\((\d+)pages?,(\d+)bytes\)', compact
    )
    if pages < 1 or size < 1 or hits != [(str(pages), str(size))]:
        raise RuntimeError("Missing or inconsistent PDF output record")


def summary_controls():
    example = "Output written on classification.pdf (19 pages, 461686 bytes)."
    for offset in range(len(example) + 1):
        output_record(example[:offset] + "\n" + example[offset:], 19, 461686)
    for broken in (
        "",
        example + example,
        example.replace("19", "18"),
        example.replace("461686", "461685"),
    ):
        try:
            output_record(broken, 19, 461686)
        except RuntimeError as e:
            if str(e) != "Missing or inconsistent PDF output record":
                raise
        else:
            raise RuntimeError("PDF output mutation accepted")
    print(
        "PASS all summary wrap positions, REJECT missing, duplicate, wrong pages or wrong byte count",
        flush=True,
    )


def compile_pdf(source, dest):
    shutil.copytree(source, dest)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC")
    for _ in range(3):
        p = subprocess.run(
            [
                "pdflatex",
                "-halt-on-error",
                "-file-line-error",
                "-interaction=nonstopmode",
                "-no-shell-escape",
                NAME + ".tex",
            ],
            env=env,
            cwd=dest,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if p.returncode:
            raise RuntimeError(p.stdout[-2300:])
    log = (dest / (NAME + ".log")).read_text(errors="replace")
    required(log)
    result = dest / (NAME + ".pdf")
    plain = subprocess.check_output(["pdftotext", str(result), "-"], text=True)
    data = result.read_bytes()
    output_record(log, plain.count("\f"), len(data))
    if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
        raise RuntimeError("Bad PDF envelope")
    if "??" in plain or "Timothy McGirl" not in plain or len(plain) < 4000:
        raise RuntimeError("Incomplete manuscript text or missing attribution")
    return data


def verify(source, scratch):
    summary_controls()
    try:
        required("LaTeX Warning: There were undefined references.")
    except RuntimeError:
        print("REJECT unresolved TeX reference control", flush=True)
    else:
        raise RuntimeError("Unresolved reference mutation accepted")
    a = compile_pdf(source, scratch / "first")
    b = compile_pdf(source, scratch / "second")
    if a != b:
        raise RuntimeError("Non-reproducible paper")
    print("PASS PDF", len(a), "bytes SHA-256", sha256(a).hexdigest(), flush=True)
    return a


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Specify one output PDF path outside the source checkout")
    root = Path(__file__).resolve().parents[1]
    dest = Path(sys.argv[1]).resolve()
    if dest.is_relative_to(root):
        raise SystemExit("Output must be outside the source checkout")
    with tempfile.TemporaryDirectory() as temp:
        dest.write_bytes(verify(root / "paper", Path(temp)))
