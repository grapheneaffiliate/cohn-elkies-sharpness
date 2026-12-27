# Sharpness of the Cohn–Elkies bound in dimensions at least three

For sphere packing in dimensions three and higher, the **Cohn–Elkies bound is sharp exactly in dimensions 8 and 24**.

**Timothy McGirl** · 27 December 2026 · Version 1.0.0 · Lean 4.37.1

[Read the paper (PDF)](https://zenodo.org/records/25682963/files/8and24-v1.0.0.pdf?download=1) · [Download the proof (ZIP)](https://zenodo.org/records/25682963/files/8and24-v1.0.0.zip?download=1) · [Zenodo record](https://doi.org/10.5281/zenodo.25682963) · [Citation](CITATION.cff)

[Theorem in Lean](Lean/SharpPair.lean) · [Definitions and quantifiers](Lean/ExplicitClassification.lean) · [Proof guide](THEOREMS.md) · [Verification record](audit/RUNS.md)

## Scope of the classification

This theorem compares the optimal density of arbitrary sphere packings
with the optimal two-point Fourier bound. The proof establishes equality
in dimensions 8 and 24 and strict inequality in every other dimension
from 3 onward. The separate result *Why eight and twenty-four?*
classifies the solutions of a system of theta and modular equations.
Those equations alone do not classify sphere packings.

## Exact statement

For every integer $d\geq3$ and separation $r>0$, let $D_d(r)$ denote
the supremum of upper number densities of $r$-separated point sets in
$\mathbb R^d$, and $B_d(r)$ the best two-point Fourier upper bound. Then

$$
D_d(r) \le B_d(r), \qquad
D_d(r)=B_d(r) \quad\Longleftrightarrow\quad d=8\ \text{or}\ d=24.
$$

The theorem ranges over arbitrary packings. It allows nonperiodic sets
and does not assume that either optimum is attained. In the two sharp
dimensions the corresponding packing fractions are

| Dimension | Attaining lattice | Fraction of space covered |
|---:|---|---:|
| 8 | $E_8$ | $\pi^4/384$ |
| 24 | Leech | $\pi^{12}/12!$ |

In every other dimension in this range the bound is strictly above the
optimum. The classification determines neither the size of that gap nor
the optimal density in those other dimensions. Dimension two is outside
the statement.

## Definition of the bound

$B_d(r)$ is the infimum of $f(0)/\widehat f(0)$ over real radial Schwartz
functions with real $\widehat f\ge0$, $\widehat f(0)>0$ and $f(x)\le0$
for $|x|\ge r$. The Fourier kernel is $\exp(-2\pi i x\cdot\xi)$.
Multiplication by the volume of a ball of radius $r/2$ converts number
density to packing fraction.

The result also holds when the infimum is replaced by a **minimum**
over real continuous integrable tests with the same signs and
normalization, without requiring radiality. A single packing can match
a single test exactly in the same two dimensions. The formalization
does not assume that either optimum has a witness.

In either sharp dimension one radial Schwartz function at each scale
works for **every** maximizing packing. It also minimizes the ratio
over any family of tests between the radial Schwartz and continuous
integrable classes.

## What the result says about an actual packing

A periodic sharp packing is a translated, rotated or reflected, scaled
copy of $E_8$ or the Leech lattice. The same conclusion holds throughout
the support of a stationary law of extremal intensity and almost surely.
Upper density alone permits bounded defects. In fact, in each sharp
dimension the same Fourier test matches both a model and a nonperiodic
packing. Every deterministic sharp packing has a centered model as a
local limit along centers tending to infinity. After one rescaling, the
packing itself contains arbitrarily large, dense samples whose squared
distances are as close to even integers as prescribed.

## Read the proof

Start with [`theorem_8_and_24`](Lean/SharpPair.lean). To inspect
the quantifiers without project abbreviations, open
[`Audit.full_statement`](Lean/ExplicitClassification.lean).
The complete proof is the Lean development. The manuscript explains
the mathematics and gives references into the code.

| Question | Lean source |
| --- | --- |
| What is optimized? | [Explicit definitions](Lean/ExplicitClassification.lean) and [continuous tests](Lean/LpoTest.lean) |
| Why must the dimension be 8 or 24? | [Equality reduction](Lean/DilEndpoint.lean), [Fourier exclusion](Lean/ExpExclude.lean), [rank bound](Lean/CutoffAndPatches.lean) |
| Why do both dimensions work? | [Lattice and test witnesses](Lean/Proposed.lean) and [density comparison](Lean/EightAndTwentyFour.lean) |
| How is the ball fraction related? | [SpherePackingConstant](Lean/VolNative.lean) |
| What if the optimizer is nonradial? | [Continuous attainment](Lean/BroadClassification.lean) |
| Which test classes have the same infimum? | [Class inclusions and exact Schwartz witnesses](Lean/TestClasses.lean) |
| Which equality cases are rigid? | [Characterizations](Lean/FullClassification.lean) and [counterexamples](Lean/Refutations.lean) |
| What survives for near equality? | [Finite local stability](Lean/Verified.lean) and [sample extraction](Lean/InsidePacking.lean) |
| Can all files be imported together? | [Full import](Lean/AllProofs.lean) |

The stability statement supplies no quantitative rate. The formal proof does not establish
publication priority or replace external review of the mathematical
definitions. This is an AI-assisted preprint. Specific credits are in
[the provenance section](paper/replay.tex).

## Verify from a clean checkout or extracted source archive

Run in the top-level source directory before creating any local build
files. The verifier is intentionally strict about unexpected files.
Store any redirected log outside the checkout.

```sh
python3 -IBS scripts/verify_release.py
```

Use a Linux host with Python 3.10 or later, Git, Lean 4.37.1 including
Lake and `leanchecker`, pdfLaTeX with Latin Modern and the packages used
in [the preamble](paper/classification.tex), and Poppler's
`pdftotext`. With Elan, install `leanprover/lean4:v4.37.1` first.
The run needs network access to GitHub, the Mathlib cache and PyPI
file storage. No authentication or pre-existing project build is
required. Set `TMPDIR` to a writable executable filesystem outside
the checkout with room for a fresh build. `CHECK_JOBS` controls the
parallelism, with a default of three.

The command checks [source locks](SOURCE.sha256), uses a new home and
build directory, retrieves pinned dependencies, builds all 1,639 local
modules with Lake and checks 2,493 explicit axiom reports. It traverses
the proof dependencies of every local theorem, replays the modules
with `leanchecker`, runs 15 supplementary arithmetic checkers, repeats
nine probes from the blind source review and tests intentional errors.
It also builds the paper twice and compares the bytes. The last line of a successful run begins
`PASS release verification`. An incomplete run has no passing status.

To save a copy of the manuscript separately, run
`python3 -IBS scripts/paper.py ../classification.pdf`.
TeX distributions can produce different PDF bytes. The release's
external checksums identify its particular PDF and source archive.

## Reproduction record

The reference machine is a Linux x86-64 cloud host with Intel Xeon
Platinum 8573C processors, a four-CPU allocation and a 32 GiB memory
limit. [The run sheet](audit/RUNS.md) describes the timing scope and
the negative controls. Each replay prints the local hardware, versions
and elapsed time. The 810 ported modules took 79 minutes 31 seconds for a separate
kernel replay on this host. The 15 arithmetic checks took about 90
seconds with two workers, including the wheel downloads. These
component times exclude the rest of the build and depend on host load.
They measure verification only.

## Archival files

The [Zenodo record](https://doi.org/10.5281/zenodo.25682963) preserves
the paper, proof archive and [SHA-256 checksums](https://zenodo.org/records/25682963/files/SHA256SUMS.txt?download=1).
The original filenames use the project name `8and24`. Download all three files to an empty directory. To verify the original
archive and all extracted sources, run

```sh
unzip 8and24-v1.0.0.zip
sha256sum -c SHA256SUMS.txt
```

This repository contains the same Lean files, arithmetic certificates
and manuscript sources as the archive. The homepage, citation and
repository links, the check for those links and the source manifest
reflect this standalone repository. Use [SOURCE.sha256](SOURCE.sha256)
for this checkout. GitHub's automatically generated archives have their
own byte representation.

## Citation and rights

Timothy McGirl (2026). *Sharpness of the Cohn–Elkies bound in dimensions at least three*. Version 1.0.0, preprint and Lean 4 proof. Zenodo.
[doi:10.5281/zenodo.25682963](https://doi.org/10.5281/zenodo.25682963)

[Citation file](CITATION.cff) · [GitHub release](https://github.com/grapheneaffiliate/cohn-elkies-sharpness/releases/tag/v1.0.0) · [Manuscript source](paper/classification.tex) · [Attribution](NOTICE)

All rights reserved in original material as detailed in [LICENSE](LICENSE).
Third-party code and data keep their [own terms](NOTICE), including
Apache 2.0 for the sphere-packing port and CC BY 4.0 for the Li tables.
