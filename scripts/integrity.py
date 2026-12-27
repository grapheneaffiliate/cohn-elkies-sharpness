"""Verify the complete source inventory and reject machine-local or sensitive material."""

import hashlib
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LOCK = "SOURCE.sha256"
TOKEN = re.compile(
    rb"\b(?:sk-(?:proj-)?|gh[pousr]_|github_pat_|rpa_|xox[baprs]-)[A-Za-z0-9_-]{12,}|\b(?:AKIA|ASIA)[A-Z0-9]{16}\b"
)
KEY = re.compile(
    rb"----+BEGIN [A-Z0-9 ]*PRIVATE KEY----+|(?:ssh-(?:ed25519|rsa)|ecdsa-sha2-[a-z0-9]+) +[A-Za-z0-9+/]{40,}|(?:authorization:\s*(?:basic|bearer)\s+)[a-z0-9._+/=-]{10,}",
    re.I,
)
SECRET = re.compile(
    rb'\b(?:zenodo(?:_api)?_token|[a-z_]*(?:api[_-]?key|password|access[_-]?token|client_secret|private[_-]?key|secret_key|passphrase))\b["\x27]?\s*[:=]\s*["\x27]?[a-z0-9.+/_-]{8,}|https?://[^@ /:\r\n]{2,60}:[^@ /\r\n]{5,100}@',
    re.I,
)
EMAIL = re.compile(rb"\b[a-z0-9._%+-]{1,62}@[a-z0-9.-]+\.[a-z]{2,16}\b", re.I)
IP = re.compile(
    rb"(?<![\w.])(?:(?:2[0-4]\d|25[0-5]|1?\d?\d)\.){3}(?:2[0-4]\d|25[0-5]|1?\d?\d)(?![\w.])"
)
LOCAL = re.compile(
    rb"(?:/(?:home|root|Users|mnt|workspace|tmp|var/tmp|private/tmp)/|\.claude[-]tmp/|[a-z]:\\(?:Users|Program Files)\\)",
    re.I,
)
RULES = (TOKEN, KEY, SECRET, EMAIL, IP, LOCAL)
BANNED = {
    ".env",
    ".ssh",
    ".gnupg",
    "__pycache__",
    ".zig-cache",
    ".lake",
    "node_modules",
    ".venv",
    ".envrc",
    ".direnv",
}
EXT = {
    ".pkl",
    ".pickle",
    ".npy",
    ".o",
    ".so",
    ".a",
    ".exe",
    ".dll",
    ".obj",
    ".olean",
    ".pyc",
    ".pem",
    ".key",
    ".p12",
    ".log",
    ".token",
    ".crt",
    ".pfx",
}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def inspect(name, data):
    f = Path(name)
    require(
        name == f.as_posix()
        and ".." not in f.parts
        and not f.is_absolute()
        and not (set(f.parts) & BANNED)
        and not f.name.startswith(".env.")
        and f.suffix.lower() not in EXT
        and re.fullmatch(r"[\w./+-]+", name),
        "Invalid source path " + name,
    )
    require(b"\x00" not in data, "Binary material " + name)
    data.decode("utf-8")
    for i, rule in enumerate(RULES):
        if i == 2 and b"=" not in data and b":" not in data:
            continue
        if i == 3 and b"@" not in data:
            continue
        require(not rule.search(data), f"Source hygiene rule {i + 1} failed in {name}")


def manifest(root):
    lines = []
    for current, dirs, files in os.walk(root, followlinks=False):
        prefix = Path(current)
        if prefix == root:
            dirs[:] = [s for s in dirs if s != ".git"]
            files = [s for s in files if s != ".git"]
        for folder in dirs:
            require(
                folder not in BANNED and not (prefix / folder).is_symlink(),
                "Local directory " + folder,
            )
        for file in files:
            path = prefix / file
            name = path.relative_to(root).as_posix()
            require(path.is_file() and not path.is_symlink(), "Linked or special file " + name)
            if name == LOCK:
                continue
            data = path.read_bytes()
            inspect(name, data)
            lines.append(f"{hashlib.sha256(data).hexdigest()}  {name}\n")
    return "".join(sorted(lines, key=lambda x: x[66:])).encode()


def self_test():
    for i, probe in enumerate(
        (
            b"gh" + b"p_" + b"t" * 27,
            b"-----BEGIN " + b"PRIVATE KEY-----",
            b"ZENODO_" + b"TOKEN=" + b"v" * 16,
            b"a@" + b"example.invalid",
            b".".join([b"198", b"51", b"100", b"9"]),
            b"/" + b"home" + b"/test/source",
        )
    ):
        require(RULES[i].search(probe), f"Hygiene mutation not detected {i}")
    for filename, payload in (
        ("payload.lean", bytes(2)),
        ("build.olean", b"x"),
        ("a/.env", b"v"),
        ("private.token", b"t"),
        ("a/../b", b"x"),
    ):
        try:
            inspect(filename, payload)
        except RuntimeError as e:
            require(str(e).startswith(("Invalid source path", "Binary material")), str(e))
        else:
            raise RuntimeError("Accepted a forbidden file type")
    print("REJECT binary content, proof object, environment file, token file and traversal")
    inspect("Lean/Test.lean", b"simp [h0.2.2.1, h0.2.2.2]")
    print("REJECT six synthetic credential, privacy and path controls", flush=True)


def compare(expected, actual):
    require(expected == actual, "Source integrity mismatch")


def verify(root):
    self_test()
    data = manifest(root)
    expected = (root / LOCK).read_bytes()
    compare(expected, data)
    try:
        compare(expected, bytes([data[0] ^ 1]) + data[1:])
    except RuntimeError as exc:
        require(str(exc) == "Source integrity mismatch", str(exc))
    else:
        raise RuntimeError("Digest mutation accepted")
    print("REJECT altered source digest", flush=True)
    print(
        "PASS",
        len(data.splitlines()),
        "source locks, zero hygiene hits, lock SHA-256",
        hashlib.sha256(data).hexdigest(),
        flush=True,
    )


if __name__ == "__main__":
    require(len(sys.argv) == 1, "No options accepted")
    verify(ROOT)
