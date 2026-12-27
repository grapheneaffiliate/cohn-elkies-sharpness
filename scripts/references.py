"""Reconcile the release metadata, proof inventory and attached documentation."""

from datetime import date
from pathlib import Path
import json
from dependencies import require

TITLE = "Sharpness of the Cohn–Elkies bound in dimensions at least three"
REPO = "https://github.com/grapheneaffiliate/cohn-elkies-sharpness"
VERSION = "1.0.0"
DAY = "2026-12-27"
RELEASE = REPO + "/releases/tag/v" + VERSION
AUTHOR = [{"family-names": "McGirl", "given-names": "Timothy"}]


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "Duplicate metadata field")
    return result


def validate(cff, zen):
    require(
        cff["cff-version"] == "1.2.0" and cff["type"] == "software" and bool(cff["message"]),
        "Citation version or type",
    )
    require(
        cff["repository-code"] == REPO
        and cff["license-url"] == REPO + "/blob/v" + VERSION + "/LICENSE"
        and "license" not in cff,
        "Citation link or rights",
    )
    for item in (cff, cff["preferred-citation"]):
        require(item["authors"] == AUTHOR and item["title"] == TITLE, "Citation credit")
        require(
            item["url"] == RELEASE and item["version"] == VERSION and item["date-released"] == DAY,
            "Citation version or date",
        )
    require(
        cff["preferred-citation"]["type"] == "unpublished"
        and cff["preferred-citation"]["year"] == date.fromisoformat(DAY).year,
        "Preprint type or year",
    )
    require(
        zen["title"] == TITLE and zen["creators"] == [{"name": "McGirl, Timothy"}], "Deposit credit"
    )
    require(
        zen["upload_type"] == "publication" and zen["publication_type"] == "preprint",
        "Deposit type",
    )
    require(zen["publication_date"] == DAY and zen["version"] == VERSION, "Deposit version or date")
    require(
        zen["access_right"] == "open"
        and zen["license"] == "other-closed"
        and all(t in zen["notes"] for t in ("All rights reserved", "Apache 2.0", "CC BY 4.0")),
        "Deposit rights",
    )
    require(zen["keywords"] == cff["keywords"] and len(zen["keywords"]) >= 5, "Deposit keywords")
    require(
        zen["related_identifiers"] == [{"identifier": RELEASE, "relation": "isIdenticalTo"}],
        "Deposit release link",
    )
    require(
        cff["abstract"].replace(">", "&gt;") in zen["description"]
        and all(
            t in zen["description"] for t in ("AI-assisted", "kernel replay", "exact arithmetic")
        ),
        "Deposit abstract",
    )
    require(
        zen.get("doi") == cff.get("doi") == cff["preferred-citation"].get("doi"), "DOI agreement"
    )


def texts(root, names):
    return [(root / name).read_text(encoding="utf-8") for name in names]


def counts(readme, runs, replay, modules, reports, groups, diagnostics, edges, probes):
    for text in (readme, runs):
        require(f"{modules:,}" in text and f"{reports:,}" in text, "Proof inventory mismatch")
    require(f"${modules}$" in replay and f"${reports}$" in replay, "Manuscript inventory mismatch")
    require(
        f"{groups} altered source files, {diagnostics - 1} alterations and {diagnostics} expected error locations"
        in runs,
        "Lean control count",
    )
    require(
        edges == 12 and "twelve individual closure checks" in runs and "Twelve selected" in replay,
        "Dependency control count",
    )
    require(probes == 9 and "Nine independent probes" in runs, "Adversarial control count")


def verify(root, modules, expected, cases, diagnostics, edges, probes):
    root = Path(root)
    cff, zen = (
        json.loads(s, object_pairs_hook=unique)
        for s in texts(root, ("CITATION.cff", ".zenodo.json"))
    )
    validate(cff, zen)
    readme, runs, paper, replay, rights, notice = texts(
        root,
        (
            "README.md",
            "audit/RUNS.md",
            "paper/classification.tex",
            "paper/replay.tex",
            "LICENSE",
            "NOTICE",
        ),
    )
    counts(readme, runs, replay, len(modules), len(expected), cases, diagnostics, edges, probes)
    for text in (readme, runs, paper):
        require("27 December 2026" in text and VERSION in text, "Date or version mismatch")
    for text in (readme, paper, notice):
        require(
            "Timothy McGirl" in text and TITLE in text.replace("--", "–"),
            "Title or creator mismatch",
        )
    for text in (readme, rights):
        require(
            "All rights reserved" in text and "Apache 2.0" in text and "CC BY 4.0" in text,
            "Rights notice mismatch",
        )
    require(RELEASE in readme and "AI-assisted" in readme, "Repository release link or credits")
    for file in ("audit/port.txt", "audit/additional.txt"):
        names = (root / file).read_text().splitlines()
        listed = (
            names if "port" in file else [x.removesuffix(".lean").replace("/", ".") for x in names]
        )
        require(
            len(set(listed)) == len(listed) == (810 if "port" in file else 21)
            and set(listed) <= modules,
            "Mismatch in " + file,
        )
    for call, args, error in (
        (validate, (cff, {**zen, "version": "0.0.0"}), "Deposit version or date"),
        (validate, (cff, {**zen, "license": "cc-by-4.0"}), "Deposit rights"),
        (validate, ({**cff, "authors": []}, zen), "Citation credit"),
        (
            counts,
            (
                readme,
                runs,
                replay,
                len(modules) + 1,
                len(expected),
                cases,
                diagnostics,
                edges,
                probes,
            ),
            "Proof inventory mismatch",
        ),
        (unique, ([("issue", 1), ("issue", 2)],), "Duplicate metadata field"),
    ):
        try:
            call(*args)
        except RuntimeError as e:
            require(str(e) == error, str(e))
        else:
            raise RuntimeError("Accepted metadata control " + error)
    print(
        "REJECT changed version, license, creator, proof inventory and duplicate field", flush=True
    )
    print(
        "PASS citation, repository, deposit and documentary inventories", VERSION, DAY, flush=True
    )
