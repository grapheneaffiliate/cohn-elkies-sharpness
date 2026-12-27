# Verification record

**Subject** — the development specified by [THEOREMS.md](../THEOREMS.md),
version 1.0.0, dated 27 December 2026. This tree is the subject of blind
review **2 of at most 3**. The external release record binds the verdict
and the isolated replay to the source digest. This document specifies
the checks without predicting their outcome.

## Fixed inputs

The authoritative byte list is [SOURCE.sha256](../SOURCE.sha256), covering
all regular source files other than itself. The verifier computes its
digest at run time. This avoids a self-referential hash. The external
archive checksums bind the manifest, the source archive and the PDF.

| Component | Revision or SHA-256 |
| --- | --- |
| Lean 4.37.1 | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Mathlib 4.37.1 | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| Sphere-Packing-Lean source | `1e98fb493088948ca7bbf47d7faed49cc5b39fc4` |
| Adapted first 535 modules | `eadf50ed1bb3c92dfcd956857ba9a322b834881a5f4abdc4e7e239fe22e5b091` |
| Adapted next 275 modules | `1085fbf364b069dadf5ed3c1ce10b5d60daee872690abb6cb1645799f5577bc5` |
| Li table for dimension 3 | `0f2d5a3224353a511911999a6c2e48d622abe0ad0341b87c8ba37418e605bbad` |
| Li table for dimension 4 | `1cf6244abfacdf8a57eb7fcc4db16cde1c31b7f13bf429c11a93f4ba08ee16fa` |

Each digest covers a sequence of modules in [port order](port.txt).
For each module concatenate its UTF-8 name, one newline, the exact bytes
of its file and one zero byte.
The [additional inventory](additional.txt) lists 21 supporting sources built
alongside the main argument. The port license and the table terms are
in [NOTICE](../NOTICE). The Lake dependencies are separately pinned in
[the package manifest](../lake-manifest.json), and the two pure-Python
wheel hashes are in [the arithmetic driver](../scripts/arithmetic.py).

## Acceptance criteria

From the extracted archive run `python3 -IBS scripts/verify_release.py`
in the top directory. There is no reduced or resume mode.

| Gate | Required observation |
| --- | --- |
| Source | Exact set and hashes, no unexpected files or symlinks, hygiene controls and a changed digest rejected |
| Dependencies | Exact Git revisions and remotes before and after compilation, matching pinned wheel hashes |
| Elaboration | Clean Lake build producing exactly 1,639 project modules, including the [joint import](../Lean/AllProofs.lean) |
| Axiom reports | Every one of 2,493 source sites emits a recognized report at the expected file and line |
| Theorem dependencies | All modules represented, every theorem inspected, twelve individual closure checks, no local axiom, only `propext`, `Classical.choice` and `Quot.sound` in the transitive axioms |
| Kernel | `leanchecker` replays all 1,639 modules with exact coverage, no failed process or missing module |
| Lean negative controls | 43 altered source files, 131 alterations and 132 expected error locations. One altered estimate yields two diagnostics |
| Arithmetic | 15 scripts, positive cases and all 42 changes rejected |
| Adversarial probes | Nine independent probes, each with its own negative control and expected reason for failure |
| Typesetting | Two matching PDF builds, three passes each, no unresolved references, no overfull boxes, bad-reference control rejected |
| Completion | Source bytes unchanged, final integrity pass and process status 0 |

The arithmetic run covers the lattice counts, level-four bounds,
low-rank tests, Mellin and Fourier estimates, periodicity, modular
coefficients and exact polynomial checks. Some are independent
cross-checks or alternative routes. The proof of the main implication
uses the declared Lean dependencies. The control harness rejects
a missing import, a timeout or a process crash as evidence of a
mathematical rejection.

## Development checks on 26 and 27 December 2026 UTC

The joint import compiled and passed kernel replay. It exposed an earlier name collision between two
different monotonicity lemmas. The name `moment_cutoff_mono` now
distinguishes the supplementary moment estimate from `cutoff_mono`
for ratios. A stand-alone raw test also has a distinct name. Keeping
the joint import is a regression check.

The combined dependency walk accounted for 18,738 local theorem
entries and 108,775 distinct constants including dependencies.
The entries include 210 repetitions of generated declarations. For
`SpherePacking.Dim24.Ineq2PsiSnum.powZ.eq_def` two proofs use
different private names for one generated splitter. The traversal
compares the types, universe parameters and definition bodies of the
two splitters, requires identical theorem bodies after that single
renaming and visits both definitions. This is an expression comparison,
not a hash comparison. All other theorem copies must agree directly.
The walk rejects an omitted module, omitted theorem, extra axiom or
missing required dependency.

## Blind source review

The first review on 26 December used source-list SHA-256
`06773d9ff1cc2aafe667fbebc635a70cde90fe60bc34695290534cf3f7167f21`.
The reviewer examined the source and wrote nine independent probes in
an isolated session. The review was separate from the Lean replay.
The first snapshot had 1,637 modules and 2,480 report sites. The two
additions are [the constant-profile boundary](../Lean/ZeroControl.lean)
and [intermediate test classes](../Lean/TestClasses.lean). The paper
now states the divisor convention in the radial inequality.

The [adapted probes](../scripts/adversarial.py) use only the Python standard
library. Each probe is run on its intended input and in a separate
process with a specific change. The harness requires the assigned
assertion to fail. The controls test the implementation and the scope
of selected lemmas. An example on a finite window does not prove a
general analytical estimate.

| Probe | Positive check | Altered input |
| --- | --- | --- |
| `cyclic` | Fourier orders, gaps and equality patterns | Signed word |
| `geometric` | Doubled E8 coordinates, Golay words and Leech contacts | One parity bit |
| `li` | Orbit masses, cosine enclosures, integer transform and dimension 16 | Smaller origin mass |
| `mellin` | Finite ranks and strip constants | Increased squared radius |
| `modular` | Shell coefficients, reverse rows and tail budgets | Changed last coefficient |
| `patch` | Dimension-seven polynomial and 8,192 buffered windows | Deleted margin |
| `sos` | Polynomial identities, square factors and exact residuals | Changed Laguerre coefficient |
| `static` | Reachability from the joint import and declaration scans | Omitted module |
| `window` | Clamped polynomial spaces and two-gap examples | Increased clamped rate |

The dimension-seven polynomial is a supplementary test. Only its
explicit coefficients and exact checks matter. The exploratory
floating-point search used to find it is unnecessary for replay.
The window tests use rational bounds for the circle constant from
two alternating arctangent series. They also include a test for the
loss of the derivative constraint and one for reversing the scale in
a monotone clipping inequality.

The typesetting check also has a regression for temporary directories
of varying lengths. A long output path caused pdfTeX to split its output
summary across lines, which an earlier parser rejected despite identical
PDF bytes. The verifier builds in each isolated typesetting directory,
compares the page and byte counts with the actual document and tests every
wrap position. It rejects missing, duplicate and inconsistent summaries.

The release checks the CFF and Zenodo records against the same title,
creator, version, license notice and repository. The CFF file uses JSON
syntax, a subset of YAML. In the preparation audit it passed the CFF
1.2.0 schema. Zenodo's [legacy schema](https://github.com/zenodo/zenodo/blob/master/zenodo/modules/deposit/jsonschemas/deposits/records/legacyrecord.json)
omits the version field. We checked the other fields against that schema
and validated the version separately as specified by the
[deposit API](https://developers.zenodo.org/#deposit-metadata). Its
[license vocabulary](https://zenodo.org/api/vocabularies/licenses/other-closed)
distinguishes reuse rights from the intended file access on publication.

## Host and timings

Independent development timings on the reference host, with other
work running, were about 80 minutes for kernel replay of the 810 ported
modules and 90 seconds for a two-worker run of the 15 supplemental
arithmetic scripts including fetching the wheels. These figures exclude
the rest of compilation and verification. Every root run prints its
own timings. The measured environment used Python 3.12.14, Git 2.56.1,
Lake 5.0.0-src+6be762c, pdfTeX 1.40.26 and Poppler 25.03.0.

## Interpretation

The reproducibility test checks Lean terms, specific numerical
certificates and the publication sources. It uses the public binary
cache for the pinned Mathlib dependencies. It builds all local Lean
sources afresh, including the external sphere-packing port. It does not
bootstrap the compiler. Independent scrutiny of the definitions and
the written guide is a separate task.
