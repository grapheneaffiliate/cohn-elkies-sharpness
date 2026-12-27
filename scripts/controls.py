"""Typecheck deliberately false or ill-typed variants in a new directory.
Each failure must locate the intended theorem, numeral or hypothesis.
A missing import, a timeout or a process crash does not qualify.
"""

import re
import shutil
import subprocess
import tempfile
from pathlib import Path


REQUIRED = {
    "AlterAlign.lean": 2,
    "AlterBlk.lean": 2,
    "AlterBroad.lean": 5,
    "AlterCenter.lean": 2,
    "AlterClass.lean": 5,
    "AlterClassification.lean": 4,
    "AlterCry.lean": 2,
    "AlterExtra.lean": 2,
    "AlterFit.lean": 2,
    "AlterFrame.lean": 2,
    "AlterFull.lean": 6,
    "AlterGeo.lean": 4,
    "AlterGram.lean": 2,
    "AlterHol.lean": 2,
    "AlterHor.lean": 2,
    "AlterInside.lean": 4,
    "AlterJoint.lean": 2,
    "AlterLocal.lean": 3,
    "AlterLow.lean": 2,
    "AlterMirror.lean": 2,
    "AlterMoments.lean": 2,
    "AlterOrb.lean": 2,
    "AlterPair.lean": 4,
    "AlterPer.lean": 2,
    "AlterRate.lean": 2,
    "AlterRigidity.lean": 4,
    "AlterRuns.lean": 2,
    "AlterShell.lean": 2,
    "AlterSlice.lean": 3,
    "AlterSos.lean": 4,
    "AlterStability.lean": 2,
    "AlterSupplement.lean": 6,
    "AlterTheta.lean": 2,
    "AlterVerified.lean": 3,
    "AlterVolume.lean": 3,
    "AlterZero.lean": 2,
    "ChangedCost.lean": 1,
    "ChangedEndpoint.lean": 1,
    "ChangedOrigin.lean": 1,
    "ChangedProbe.lean": 2,
    "Changes.lean": 20,
    "Control.lean": 4,
    "Threshold.lean": 1,
}
OBSERVED = {}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def run(args, cwd, env, *, reject):
    require(reject and args[0] == "lean", "Invalid test command")
    p = subprocess.run(
        args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    require(p.returncode == 1, f"Expected a Lean rejection for {args}\n{p.stdout}")
    reasons = re.findall(r"^[^\n]*?[.]lean:\d+:\d+: error:", p.stdout, re.M)
    require(
        reasons
        and all(
            w not in p.stdout.lower()
            for w in (
                "unknown module",
                "unknown identifier",
                "unknown constant",
                "maximum heartbeats",
                "deterministic timeout",
                "unknown namespace",
                "stack overflow",
                "failed to synthesize instance of type class",
            )
        ),
        p.stdout,
    )
    name = Path(args[-1]).name
    require(
        name not in OBSERVED and REQUIRED.get(name) == len(reasons), "Unexpected rejection " + name
    )
    OBSERVED[name] = len(reasons)
    print("DIAGNOSTICS", args[-1], len(reasons), flush=True)
    return p.stdout


ROOTS = ["CEWitness", "EndpointExample", "Cutoff", "CEBadPairs", "LargeWitness"]


def base_controls(tmp, env, objects):
    tests = [
        (
            "ProofBoundary",
            "open Sharpness Sharpness.Packing\nexample : LP 1000 (radius 1000) < 1 := upper_mellin_witness",
            "upper_mellin_witness",
        ),
        (
            "CEBadPairs",
            "example (d : ℕ) (h : ¬ Patches d 1) : ∀ᶠ R : ℝ in Filter.atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ t : Finset (Space d), (∀ x ∈ t, x ∈ Metric.closedBall 0 R) → Separated 1 (t : Set (Space d)) → (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ Off ε x y) → (t.card:ℝ) < cap d 1 R := no_large_clean_set h",
            "no_large_clean_set",
        ),
        (
            "ProofBoundary",
            "example (d : ℕ) (hd : 0 < d) (hp : Patches d (unitRadius d)) : d < 992 := (patch_range hd hp).2.1",
            "992",
        ),
        ("CESelection", "example : Patches 24 3 := leech_patches", "leech_patches"),
        ("CESelection", "example : Patches 8 2 := eight_patches", "eight_patches"),
        ("ExGolay", "example : Leech.Golay.C.index = 4095 := Leech.Golay.index", "4095"),
        (
            "MinBound",
            "example (d : ℕ) (hd : 0 < d) : MinimumBound (d+1) := minimum_bound d hd",
            "minimum_bound",
        ),
        (
            "CESelection",
            "example (d : ℕ) (hd : 0 < d) (h : density d 1 = ENNReal.ofReal (LP d 1)) : ∃ S : Set (Space d), Special (2 * unitRadius d) S := (sharp_iff_special hd one_pos).mp h",
            "2 * unitRadius",
        ),
        (
            "CEWitness",
            "example : Sharpness.Packing.ApproxPatch 8 2 5 2 := Sharpness.Packing.two_point_patch",
            "two_point_patch",
        ),
        (
            "CEFiniteCriterion",
            "open Sharpness.Packing\nexample (d : ℕ) (hd : 0 < d) (h : Patches d (unitRadius d)) : 16 ∣ d := (patches_force hd h).1",
            "16 ∣ d",
        ),
        (
            "CEGridEight",
            "open Sharpness.Packing\nexample (d : ℕ) (hd : 0 < d) (h : DenseGrid d) : 8 ∣ d+1 := dense_grid_eight d hd h",
            "dense_grid_eight",
        ),
        (
            "CEProof",
            "open Sharpness.Packing\nexample : density 8 1 < ENNReal.ofReal (LP 8 1) := cohn_elkies 8 (by decide) 1 (by norm_num)",
            "cohn_elkies",
        ),
        (
            "CEUnit",
            "example : Sharpness.Packing.LP 8 (Sharpness.Packing.unitRadius 8) = 2 := Sharpness.Packing.lp_unit 8 (by decide)",
            "lp_unit",
        ),
        (
            "CEAttain",
            "open Sharpness.Packing\nexample : ∃ S : Set (Space 8), Separated 1 S ∧ upper S > density 8 1 := density_attained 8 (by decide) 1 (by norm_num)",
            "density_attained",
        ),
        (
            "CEGrid",
            "open Sharpness.Packing\nexample (S : Set (Space 8)) (h : SquaredGrid 2 S) (x : Space 8) (hx : x ∈ hullZ S) : ∃ n : ℕ, ‖x‖^2 = 2*n+1 := hullZ_even h hx",
            "hullZ_even",
        ),
        (
            "RamInfinite",
            "open Sharpness.JetRank\nexample : 11 * (43 : ℤ) * e2 43 = mul e2 e2 43 - e4 43 := (ramAll 43).1",
            "ramAll 43",
        ),
        (
            "Why",
            "example : Sharpness.JetRank.Compatible 16 := Sharpness.JetRank.compatible8",
            "Compatible 16",
        ),
        (
            "Why",
            "example : Sharpness.ThetaPhase.Orbit 8 1 (-5) := Sharpness.ThetaPhase.orbit_eight",
            "Orbit 8 1 (-5)",
        ),
        (
            "EndpointExample",
            "open Sharpness.Dilation.Example\nexample : HasDerivAt F (-1/121) 2 := slopes.1",
            "121",
        ),
        (
            "EndpointExample",
            "open Sharpness.JetRank\nexample : (mono 0 1 0 1).1 = 241 := by decide +kernel",
            "is false",
        ),
    ]
    file = tmp / "Changes.lean"
    blocks = ["import Sharpness." + name for name in ROOTS] + [""]
    seen = []
    for mod, test, reason in tests:
        require((objects / "Sharpness" / (mod + ".olean")).is_file(), mod)
        blocks.extend(test.splitlines())
        seen.append((len(blocks), reason))
    file.write_text("\n".join(blocks) + "\n")
    out = run(["lean", file.name], tmp, env, reject=True)
    errors = re.findall(
        r"^Changes.lean:(\d+):\d+: error[^\n]*.*?(?=^Changes.lean:|\Z)", out, re.S | re.M
    )
    require(len(errors) == len(tests), out)
    for n, reason in seen:
        found = re.search(
            rf"^Changes.lean:{n}:\d+: error.*?(?=^Changes.lean:|\Z)", out, re.S | re.M
        )
        require(found and reason in found.group(0), out)
        print("REJECT", reason)
    print("PASS", len(tests), "negative controls")


def run_extra(tmp, env):
    control = """import Boundaries
import Sharpness.CENarrow
open Sharpness.Packing
example : gridKernel 1 = 0 := by simp [gridKernel,Real.exp_ne_zero]
example : 8 < LP 16 (Real.sqrt 2) := Li.sixteen_lower
example : SmallEnergy 16 (unitRadius 16) := Li.no_patches_sixteen
example : 1/8 < LP 4 2 := Li.body_lower
"""
    (tmp / "Control.lean").write_text(control)
    reject = run(["lean", "Control.lean"], tmp, env, reject=True)
    for j, reason in enumerate(["False", "sixteen_lower", "no_patches_sixteen", "body_lower"], 4):
        m = re.search(rf"^Control.lean:{j}:\d+: error.*?(?=^Control.lean:|\Z)", reject, re.S | re.M)
        require(m and reason in m[0], reject)
        print("REJECT", reason)
    old = "‖x‖ ≥ 2 → (f x).re ≤ 0"
    code = (tmp / "CheckedChain.lean").read_text()
    require(code.count(old) == 1, "Leech mutation site")
    (tmp / "Threshold.lean").write_text(code.replace(old, old.replace("≥ 2", "≥ 3")))
    msg = run(["lean", "Threshold.lean"], tmp, env, reject=True)
    require("application type mismatch" in msg.lower() and "f_cohnElkies₁" in msg, msg)
    print("REJECT Leech threshold 3")
    altered = """import LowExact
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 512
open Sharpness.Packing.Li Sharpness.Packing.Li.Pack
example : tableOk 53 (2^52) (W3.Q.set 0 (2^52 - 3)) = true := by decide +kernel
example : supportOk 300 16 4 66 (2^57) (W4.A + place 300 1) = true := by decide +kernel
"""
    (tmp / "AlterLow.lean").write_text(altered)
    log = run(["lean", "-j1", "AlterLow.lean"], tmp, env, reject=True)
    require(
        re.search(r"^AlterLow.lean:6:\d+: error: .*?tableOk 53 .*?is false", log, re.M | re.S)
        and re.search(
            r"^AlterLow.lean:7:\d+: error: .*?supportOk 300 .*?place 300 1", log, re.M | re.S
        ),
        log,
    )
    print("REJECT changed DC term and spurious mass below the minimum radius")
    invalid = """import SosUpper3
import SosUpper4
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
open Sharpness.Packing.CdLS
example : 0 < ent (D3.q.set 0 (-1)) 0 := by decide +kernel
example : kernelsOk 3 D4.Y = true := by decide +kernel
example : expOk D4.A (D4.E - 1) = true := by decide +kernel
example : D3.A * obj D3.p D3.Y * 10000001 * 10^6 < S * 6 * mass D3.q * 10000000 * 770270 := by decide +kernel
"""
    (tmp / "AlterSos.lean").write_text(invalid)
    diagnostics = run(["lean", "-j1", "AlterSos.lean"], tmp, env, reject=True)
    for i, reason in enumerate(
        ["List.set D3.q 0 (-1)", "kernelsOk 3 D4.Y", "D4.E - 1", "770270"], 7
    ):
        block = re.search(
            rf"^AlterSos.lean:{i}:\d+: error: .*?(?=^AlterSos.lean:|\Z)", diagnostics, re.M | re.S
        )
        require(block and reason in block[0] and "is false" in block[0], diagnostics)
        print("REJECT", reason)
    print("PASS 11 additional negative controls", flush=True)


def dual_controls(tmp, env):
    src = (tmp / "Sharpness" / "Theta32.lean").read_text()
    require(src.count("K := 19551") == 1, "Expected right-hand coefficient bound")
    (tmp / "ChangedCost.lean").write_text(src.replace("K := 19551", "K := 19550"))
    log = run(["lean", "ChangedCost.lean"], tmp, env, reject=True)
    require(all(k in log for k in ("19550", "19551", "right", "mismatch")), log)
    print("REJECT lowered right-hand bound 19550")
    changed = """import Sharpness.Theta32
open Sharpness.Tables Sharpness.Packing.Asym.D32
example : check 16 (resT.set 16 0) (fun j => el e4T j + -15 * el corrT j) = true := by
  decide +kernel
"""
    (tmp / "ChangedEndpoint.lean").write_text(changed)
    log = run(["lean", "ChangedEndpoint.lean"], tmp, env, reject=True)
    require("is false" in log and "resT" in log, log)
    print("REJECT altered final Fourier coefficient")
    print("PASS 2 additional negative controls")
    contact_controls(tmp, env)
    dimension_controls(tmp, env)


def contact_controls(tmp, env):
    source = (tmp / "Sharpness" / "CEProbe.lean").read_text()
    require(source.count("δ^2*M < 40*η*N") == 2, "Expected quadratic bound")
    (tmp / "ChangedProbe.lean").write_text(source.replace("δ^2*M < 40*η*N", "δ^2*M < 39*η*N", 1))
    log = run(["lean", "ChangedProbe.lean"], tmp, env, reject=True)
    require("linarith" in log and "39" in log, log)
    print("REJECT reduced marked point coefficient 39")
    changed = """import Sharpness.CEInterior
open Sharpness.Packing
example : ∃ f : Space 8 → ℂ, IntegrableOptimizer (unitRadius 8) f ∧ (f 0).re < 1 ∧ ∀ x ≠ 0, (f x).re < 1 := by
  obtain ⟨f,hf,_,h,hp⟩ := eight_peak_witness
  exact ⟨f,hf,h,hp⟩
"""
    (tmp / "ChangedOrigin.lean").write_text(changed)
    log = run(["lean", "ChangedOrigin.lean"], tmp, env, reject=True)
    require("mismatch" in log and ".re = 1" in log and ".re < 1" in log, log)
    print("REJECT strict peak applied at the origin")
    print("PASS 2 contact controls")


def dimension_controls(tmp, env):
    changes = {
        "Mirror": """import Sharpness.MirrorTheorem
open Sharpness.Mellin.Mirror
example : checkShape 48 12 2 = true := by decide +kernel
example : number 6 3 1 := by decide +kernel
""",
        "Theta": """import Sharpness.GridDimensions
open Sharpness.Packing.Asym Sharpness.Packing.Asym.FiniteWeights Sharpness.Tables
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
example : profileOk tabU tabV 12 65536 D48.p (D48.P.set 12 0) = true := by decide +kernel
example : corrOk 4 9 (rev 18 (D72.W.set 18 0)) D72.p
    4590825900699617810618560025788319467652943996148377 1155078948784 = true := by decide +kernel
""",
    }
    for key, code in changes.items():
        src = "Alter" + key + ".lean"
        (tmp / src).write_text(code)
        log = run(["lean", src], tmp, env, reject=True)
        reasons = (
            ("checkShape 48 12 2", "(kernel) application type mismatch", "number 6 3 1", "is false")
            if key == "Mirror"
            else ("List.set D48.P 12 0", "List.set D72.W 18 0", "is false")
        )
        require(log.count("error:") == 2 and all(r in log for r in reasons), log)
        if key == "Theta":
            require(log.count("is false") == 2, log)
        print("REJECT both mutations in", key)
    print("PASS 4 cutoff controls")


def check_geometry(tmp, env):
    (tmp / "AlterGeo.lean").write_text("""import GeoConditions
open Sharpness.Packing Sharpness.Packing.Angular
open scoped Real
example : Real.cos 0 ≤ Real.cos π := by norm_num
example : (2*100+1:ℝ)^3 ≥ 2^100 := by norm_num
example {d : ℕ} {f : Space d → ℂ} {r δ : ℝ} (h : ContactGeometry r f δ) (i : Fin d) :
    ∃ m : ℝ, 0 < m ∧ HasDerivAt (profile f (frame d i)) m r :=
  h.simple.inward i
example {d : ℕ} {S : Strain.Op d} (hs : S.toLinearMap.IsSymmetric) (hn : ‖S‖ = 1) :
    ∃ i, 1/2 > |hs.eigenvalues rfl i| :=
  Strain.eig_big hs hn
""")
    log = run(["lean", "-j1", "AlterGeo.lean"], tmp, env, reject=True)
    for i, reason in [
        (4, "⊢ False"),
        (5, "⊢ False"),
        (8, "h.simple.inward i"),
        (11, "Strain.eig_big hs hn"),
    ]:
        block = re.search(
            rf"^AlterGeo.lean:{i}:\d+: error: .*?(?=^AlterGeo.lean:|\Z)", log, re.M | re.S
        )
        require(block and reason in block[0], log)
    print(
        "REJECT reversed phase bound, impossible contact ball size, positive contact slope and reversed spectral comparison",
        flush=True,
    )

    (tmp / "AlterFit.lean").write_text("""import FitUniform
open Sharpness.Packing Sharpness.Packing.Rigid Sharpness.Packing.Rigid.Tangent
open Filter
example {d : ℕ} (s : Finset (Space d)) (w : Space d → Space d) : mass s w < 0 :=
  mass_nonneg s w
example {d : ℕ} {P : Params} (X : ℕ → State d P)
    (hr : Tendsto (fun n => (X n).R) atTop atTop) (x : Space d) :
    rate X (x+x) = 3*rate X x :=
  doubling X hr x
""")
    log = run(["lean", "-j1", "AlterFit.lean"], tmp, env, reject=True)
    for i, reason in [(5, "mass_nonneg s w"), (9, "doubling X hr x")]:
        block = re.search(
            rf"^AlterFit.lean:{i}:\d+: error: Type mismatch(?P<msg>.*?)(?=^AlterFit.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT negative square mass and altered dyadic factor", flush=True)

    (tmp / "AlterExtra.lean").write_text("""import FitPairs
open Sharpness.Packing Sharpness.Packing.Rigid Sharpness.Packing.Rigid.Tangent
open Sharpness.Packing.Rigid.RigidPair
example {d : ℕ} {P : Params} (Y : State d P) (t : ℝ) (e : Exact Y t)
    (x y : Space d) (hx : x ∈ Y.s) (hy : y ∈ Y.s) (h : dist x y = P.r) :
    inner ℝ (Y.w x - Y.w y) (x-y) - t*‖Y.w x-Y.w y‖^2 = 0 :=
  e.eq x hx y hy h
example {d : ℕ} {P : Params} (Y : State d P) (t : ℝ) (e : Exact Y t) :
    ¬Long Y :=
  e.long
""")
    log = run(["lean", "-j1", "AlterExtra.lean"], tmp, env, reject=True)
    for i, reason in [(7, "e.eq x hx y hy h"), (10, "Exact.long e")]:
        block = re.search(
            rf"^AlterExtra.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterExtra.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT altered length identity and negated contact bound", flush=True)

    (tmp / "AlterAlign.lean").write_text("""import FitAlign
open Sharpness.Packing Sharpness.Packing.Rigid Sharpness.Packing.Rigid.Decay
example (q : ℝ) (k : ℕ) : err q (k+1) = err q k * 2 :=
  err_succ q k
example (P : Params) (d : ℕ) (q : ℝ) (h : Small P q) :
    ∃ A W : ℝ, 0 < A ∧ W < 0 ∧ Shrinks P d q A W :=
  correction P d h
""")
    log = run(["lean", "-j1", "AlterAlign.lean"], tmp, env, reject=True)
    for i, reason in [(4, "err_succ q k"), (7, "correction P d h")]:
        block = re.search(
            rf"^AlterAlign.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterAlign.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT doubled error and reversed depth", flush=True)

    (tmp / "AlterHor.lean").write_text("""import HorWitness
open Sharpness.Packing Sharpness.Packing.Horizon
open scoped SchwartzMap
example {d : ℕ} (φ : 𝓢(Space d,ℂ)) :
    (∫ x, ft φ x) = -φ 0 :=
  ft_total φ
example {d : ℕ} {X : Set (Space d)} {f : Space d → ℂ} {P : Rigid.Params}
    (h : Witness P f X) {x y : Space d} (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) :
    f (x-y) = 1 :=
  h.zeros hx hy hn
""")
    log = run(["lean", "-j1", "AlterHor.lean"], tmp, env, reject=True)
    for i, reason in [(6, "ft_total φ"), (10, "Witness.zeros h hx hy hn")]:
        block = re.search(
            rf"^AlterHor.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterHor.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT reversed integral and altered witness zero", flush=True)

    (tmp / "AlterHol.lean").write_text("""import HolUnique
open Sharpness.Packing Sharpness.Packing.Horizon Sharpness.Packing.Horizon.Boundary
open scoped RealInnerProductSpace
example {d : ℕ} {e : Space d} {X Y : Set (Space d)} {r D W q : ℝ} {h : Space d → ℂ}
    (hr : 0 < r) (hs : Separated r X) (ht : Separated r Y) (he : ‖e‖ = 1)
    (hd : 0 ≤ D) (hw : 0 < W) (hq : 0 < q) (hq' : q ≤ 1) (hqr : 2*q < r)
    (h₁ : Tail e X Y D W q) (h₂ : Tail e Y X D W q)
    (hh : High h) (hx : Spectral h X) (hy : Spectral h Y) : X ≠ Y :=
  halfspace hr hs ht he hd hw hq hq' hqr h₁ h₂ hh hx hy
example (z : ℂ) (t : ℝ) :
    ‖wave z t‖ = Real.exp (-2 * Real.pi * z.im * t) :=
  wave_norm z t
""")
    log = run(["lean", "-j1", "AlterHol.lean"], tmp, env, reject=True)
    for i, reason in [(9, "halfspace hr hs ht he"), (12, "wave_norm z t")]:
        block = re.search(
            rf"^AlterHol.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterHol.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT reversed uniqueness and wrong exponential sign", flush=True)

    (tmp / "AlterOrb.lean").write_text("""import OrbTypes
open Sharpness.Packing Sharpness.Packing.Horizon Sharpness.Packing.Rigid
example {d : ℕ} {X : Set (Space d)} {P : Params} {f : Space d → ℂ}
    (h : Witness P f X) : ¬FewRoots X :=
  Witness.few h
example {d : ℕ} {X Y : Set (Space d)} {R q A W : ℝ} {x : Space d}
    {P : Params} {f : Space d → ℂ} (h : Miss P f X Y x R q A W) :
    R + A ≤ ‖x‖ :=
  Miss.inner h
""")
    log = run(["lean", "-j1", "AlterOrb.lean"], tmp, env, reject=True)
    for i, reason in [(5, "Witness.few h"), (9, "Miss.inner h")]:
        block = re.search(
            rf"^AlterOrb.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterOrb.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT negated finite-root conclusion and reversed mismatch margin", flush=True)

    (tmp / "AlterCry.lean").write_text("""import CryLattice
open Sharpness.Packing Sharpness.Packing.Horizon Sharpness.Packing.Horizon.Crystal
open Sharpness.Packing.Rigid Sharpness.Packing.Rigid.RigidPair
example {d : ℕ} {X : Set (Space d)} {P : Params} {f : Space d → ℂ} {S : Motion d}
    (h : Witness P f X) (h₀ : 0 ∈ X) (hs : Preserves X S)
    (ht : Tilt S.O (1/16)) {x : Space d} (hp : x ∈ periods X) : S.O x = -x :=
  period_fixed h h₀ hs ht hp
example {d : ℕ} {X : Set (Space d)} {P : Params} {f : Space d → ℂ}
    (h : Witness P f X) (h₀ : 0 ∈ X) : ¬RelDense (periods X : Set (Space d)) :=
  period_cover h h₀
""")
    log = run(["lean", "-j1", "AlterCry.lean"], tmp, env, reject=True)
    for i, reason in [(7, "period_fixed h h₀ hs ht hp"), (10, "period_cover h h₀")]:
        block = re.search(
            rf"^AlterCry.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterCry.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT flipped translation vector and negated coarse coverage", flush=True)

    (tmp / "AlterGram.lean").write_text("""import CryRegular
open Sharpness.Packing Sharpness.Packing.Horizon Sharpness.Packing.Horizon.Crystal
open Sharpness.Packing.Rigid
open scoped RealInnerProductSpace
example {d : ℕ} {X : Set (Space d)} {P : Params} {f : Space d → ℂ} {x y : Space d}
    (h : Witness P f X) (h₀ : 0 ∈ X) (hx : x ∈ hullZ X) (hy : y ∈ hullZ X) :
    ⟪x,y⟫ ∉ Submodule.span ℚ ({P.r^2} : Set ℝ) :=
  rational_gram h h₀ hx hy
example {d : ℕ} {X : Set (Space d)} {P : Params} {f : Space d → ℂ}
    (h : Arithmetic P f X) : ∃ N : ℕ, 0 < N ∧ SquaredGrid (P.r^2 * N) X :=
  Arithmetic.grid h
""")
    log = run(["lean", "-j1", "AlterGram.lean"], tmp, env, reject=True)
    for i, reason in [(8, "rational_gram h h₀ hx hy"), (11, "Arithmetic.grid h")]:
        block = re.search(
            rf"^AlterGram.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterGram.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT negated rational pairing and inverted grid scale", flush=True)

    (tmp / "AlterPer.lean").write_text("""import PerExact
open MeasureTheory Sharpness.Packing Sharpness.Packing.Periodic
open Sharpness.Packing.Horizon Sharpness.Packing.Horizon.Crystal
variable {d : ℕ} {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
example : ZLattice.covolume (dual L) volume * ZLattice.covolume L volume = 2 :=
  covol_dual L
example {X : Set (Space d)} {s : Finset (Space d)} {a b : ℝ} {P : Rigid.Params}
    {f : Space d → ℂ} (he : ExactSteps L s X a b) (h : Reps L X s)
    (ha : Arithmetic P f X) (hd : 0 < d) (hp : P.r = unitRadius d) : d = 8 ∨ d = 16 :=
  ExactSteps.dimensions he h ha hd hp
""")
    log = run(["lean", "-j1", "AlterPer.lean"], tmp, env, reject=True)
    for i, reason in [(6, "covol_dual L"), (10, "ExactSteps.dimensions he h ha hd hp")]:
        block = re.search(
            rf"^AlterPer.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterPer.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print(
        "REJECT wrong reciprocal covolume product and substitution of dimension sixteen", flush=True
    )

    (tmp / "AlterSlice.lean").write_text("""import PerPair
open Sharpness Sharpness.Packing Sharpness.Packing.Periodic
open scoped RealInnerProductSpace
variable {d n m : ℕ} [NeZero n] {X : Set (Space d)} {x y : Space d}
example (h : Slice n m X x y) : x ∉ X :=
  h.1
example (h : Selected n m 1 X x y) : m = 0 :=
  h.1
example (x : Space d) : n • part n x = -x :=
  nat_part x
""")
    log = run(["lean", "-j1", "AlterSlice.lean"], tmp, env, reject=True)
    for i, reason in [(6, "h.left"), (8, "h.left"), (10, "nat_part x")]:
        block = re.search(
            rf"^AlterSlice.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterSlice.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT absent starting point, zero maximal order and reversed scaling", flush=True)

    (tmp / "AlterLocal.lean").write_text("""import PerScale
open Sharpness.Packing Sharpness.Packing.Periodic
variable {d N n T E U D : ℕ} [NeZero n] {L : Submodule ℤ (Space d)}
variable {X : Set (Space d)} {s : Finset (Space d)} {a b : ℝ}
example (h : MeshPair X s L a b N n T E U D) (ha : 0 < a) (hb : 0 < b)
    (he : a*b = N) : step a T E * step (b*n^2) U D = 3 :=
  (h.balance ha hb he).2.2
example (h : NullPair L a n) (hf : Form L a) : NullPair L a (n*n+1) :=
  h.lift hf
example (h : LocalMesh L a n T E X) : T = 0 :=
  h.1
""")
    log = run(["lean", "-j1", "AlterLocal.lean"], tmp, env, reject=True)
    for i, reason in [(7, "MeshPair.balance h"), (9, "NullPair.lift h"), (11, "h.left")]:
        block = re.search(
            rf"^AlterLocal.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterLocal.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT altered gap product, lifting modulus and zero phase step", flush=True)

    (tmp / "AlterCenter.lean").write_text("""import CirCenter
open Sharpness.Packing Sharpness.Packing.Periodic Sharpness.Packing.Periodic.Circle
variable {d n K : ℕ} {a : ℝ} {B : Module.Basis (Fin d) ℝ (Space d)} {x : Space d}
example (hs : Sieve (lattice B) a x n K) (hn : 2 ∣ n) :
    gaussSum B a x 1 2 0 = 1 :=
  hs.center_small (h:=1) (q:=2) (by simp) (by decide) hn
example : gaussSum B a x 0 1 0 = 0 :=
  center_one _ _ _
""")
    log = run(["lean", "-j1", "AlterCenter.lean"], tmp, env, reject=True)
    for i, reason in [(6, "Sieve.center_small hs"), (8, "center_one")]:
        block = re.search(
            rf"^AlterCenter.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterCenter.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT reversed constant and half-period coefficients", flush=True)

    (tmp / "AlterShell.lean").write_text("""import CirFive
open Sharpness.Packing Sharpness.Packing.Periodic Sharpness.Packing.Periodic.Circle
example : ∃ k : ℕ, 0 < k ∧ Progression ((lattice (cubic 5)) : Set (Space 5)) 2 k (1/2) :=
  five_squares
example : ∃ x : ℝ, x < 0 ∧ 0 < (projected 5 x).re :=
  arch_positive (by decide : 5 ≤ 5)
""")
    log = run(["lean", "-j1", "AlterShell.lean"], tmp, env, reject=True)
    for i, reason in [(4, "five_squares"), (6, "arch_positive")]:
        block = re.search(
            rf"^AlterShell.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterShell.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT half-integral five-square shells and negative Fourier scale", flush=True)

    (tmp / "AlterRuns.lean").write_text("""import CirSupply
open Sharpness.Packing Sharpness.Packing.Periodic Sharpness.Packing.Periodic.Circle
example {Z : ℝ → Prop} {a b : ℝ} (h : Pattern Z a b) : a ≤ b :=
  h.gap
example {d : ℕ} {r : ℝ} (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) : d = 8 ∨ d = 24 :=
  scene_of_equality hd hr he
""")
    log = run(["lean", "-j1", "AlterRuns.lean"], tmp, env, reject=True)
    for i, reason in [(4, "h.gap"), (7, "scene_of_equality")]:
        block = re.search(
            rf"^AlterRuns.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterRuns.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT reversed block bound and deletion of the strict alternative", flush=True)

    (tmp / "AlterMoments.lean").write_text("""import DilEndpoint
open MeasureTheory Sharpness.Packing Sharpness.Packing.Periodic.Dilation
variable {d : ℕ} {f : Space d → ℂ}
example (h : Moments f) : Integrable (fun x : Space d => ‖x‖^11 * ‖f x‖^2) :=
  h.tenth
example (h : Moments f) : Integrable (fun x : Space d => ‖x‖^4 * ‖f x‖) :=
  h.third
""")
    log = run(["lean", "-j1", "AlterMoments.lean"], tmp, env, reject=True)
    for i, reason in [(5, "h.tenth"), (7, "h.third")]:
        block = re.search(
            rf"^AlterMoments.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterMoments.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT raising either analytic moment by one", flush=True)

    (tmp / "AlterBlk.lean").write_text("""import BlkExample
open Sharpness.Packing.Clamp
open scoped Real
example {Z : ℝ → Prop} {s σ k ε L J : ℝ} (h : Budget Z s σ k ε L J) :
    (2*π)^2*s*L ≤ k*σ^3*J :=
  h.weight
example : ∃ w f g h, Jet w f g h ∧ Piece (Pin w f) 2 1 1 0 1 ∧ w (1/2) = 1/15 :=
  example_jet
""")
    log = run(["lean", "-j1", "AlterBlk.lean"], tmp, env, reject=True)
    for i, reason in [(6, "h.weight"), (8, "example_jet")]:
        block = re.search(
            rf"^AlterBlk.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterBlk.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT wrong squared speed and wrong quartic midpoint", flush=True)

    (tmp / "AlterRate.lean").write_text("""import WinEstimate
open Sharpness.Packing Sharpness.Packing.Window MeasureTheory
open scoped RealInnerProductSpace
variable {d : ℕ} {f : Space d → ℂ} {y ξ : Space d} {s c R a C : ℝ}
example (h : Estimate f s c R a C) (hy : R ≤ ‖y‖) (hi : Integrable (row f s c y)) :
    (∫ ξ, row f s c y ξ) ≤ C * heat (2*a) y :=
  h.upper y hy hi
example (y ξ : Space d) : ⟪ξ,y⟫^3 ≤ U y * U ξ :=
  inner_sq y ξ
""")
    log = run(["lean", "-j1", "AlterRate.lean"], tmp, env, reject=True)
    for i, reason in [(7, "h.upper y hy hi"), (9, "inner_sq y ξ")]:
        block = re.search(
            rf"^AlterRate.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterRate.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT altered Gaussian rate and cubed inner product", flush=True)

    (tmp / "AlterFrame.lean").write_text("""import FrmControl
open Sharpness.Packing
example : Frame.EvenGrid Example.L := Eight.even_norm
example : ∃ e : Frame.Orientation, e '' (Example.L : Set (Space 8)) = (Eight.lattice : Set (Space 8)) :=
  Frame.example_eight
""")
    log = run(["lean", "-j1", "AlterFrame.lean"], tmp, env, reject=True)
    for i, reason in [(3, "Frame.EvenGrid Example.L"), (5, "Example.L")]:
        block = re.search(
            rf"^AlterFrame.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterFrame.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT cubic substitution in the evenness and E8 isometry statements", flush=True)

    (tmp / "AlterRigidity.lean").write_text("""import RgdControl
open Sharpness.Packing Sharpness.Packing.Rigidity
open MeasureTheory
example : Separated 2 (Eight.lattice : Set (Space 8)) := example_eight.1
example : upper (model 24 : Set (Space 24)) = 2 := example_twenty_four.2.2.1
example : ∃ S : Set (Space 8), Separated 1 S ∧ upper S = density 8 1 ∧ Shape 1 S :=
  unrestricted_counterexample (Or.inl rfl) one_pos
example : ∃ μ : Measure (Space 24), IsProbabilityMeasure μ ∧
    VagueStationary μ (orbit (model 24 : Set (Space 24))) 2 2 ∧
    VagueSupport μ (orbit (model 24 : Set (Space 24))) 2 (model 24) :=
  example_twenty_four.2.2.2
""")
    log = run(["lean", "-j1", "AlterRigidity.lean"], tmp, env, reject=True)
    for i, reason in [
        (4, "example_eight.left"),
        (5, "example_twenty_four.right.right.left"),
        (7, "¬Shape"),
        (11, "example_twenty_four.right.right.right"),
    ]:
        block = re.search(
            rf"^AlterRigidity.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterRigidity.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT shifted intensity, minimum, density, and unconditional rigidity", flush=True)

    (tmp / "AlterVolume.lean").write_text("""import VolScale
open Sharpness Sharpness.Packing
open scoped Real
example : Volume.oneBall 8 (radius 8) = ENNReal.ofReal (π^4 / 383) := Volume.one_eight
example : Volume.oneBall 24 (radius 24) = ENNReal.ofReal (π^12 / ↑(Nat.factorial 11)) := Volume.one_twenty_four
example {d : ℕ} {r : ℝ} (hr : 0 ≤ r) : Volume.optimum d r = Volume.oneBall d r * density d r :=
  Volume.optimum_eq d (show 0 < r from hr)
""")
    log = run(["lean", "-j1", "AlterVolume.lean"], tmp, env, reject=True)
    for i, reason in [(4, "π ^ 4 / 383"), (5, "Nat.factorial 11"), (7, "0 ≤ r")]:
        block = re.search(
            rf"^AlterVolume.lean:{i}:\d+: error: Type mismatch.*?(?=^AlterVolume.lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
    print("REJECT incorrect packing volumes and nonpositive separation", flush=True)


def joint_controls(tmp, env):
    (tmp / "AlterJoint.lean").write_text("""import Combined
open Sharpness.Packing
example : DenseGrid 16 := (grid_iff_dimensions (d:=16) (by decide)).mpr (by decide +kernel)
example : EvenCertificate 24 (unitRadius 24) := normalized_example (Or.inl rfl)
""")
    log = run(["lean", "AlterJoint.lean"], tmp, env, reject=True)
    require(
        re.search(
            r"^AlterJoint.lean:3:\d+: error: .*?16 = 8 ∨ 16 = 24.*?is false", log, re.M | re.S
        )
        and re.search(r"^AlterJoint.lean:4:\d+: error: .*?24 = 8", log, re.M | re.S),
        log,
    )
    print("REJECT dimension 16 grid and incorrect assignment of the Leech example", flush=True)
    print("PASS joint examples and patch classification", flush=True)
    (tmp / "AlterClassification.lean").write_text("""import EightAndTwentyFour
open Sharpness.Packing
variable {d : ℕ} {r : ℝ}
example (hd : 3 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 16 :=
  eight_and_twenty_four d hd r hr
example (hr : 0 < r) : density 16 r = ENNReal.ofReal (LP 16 r) :=
  (eight_and_twenty_four 16 (by decide) r hr).mpr (by decide +kernel)
example (hd : 2 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24 :=
  eight_and_twenty_four d hd r hr
example (hd : 3 ≤ d) (hr : 0 ≤ r) :
    density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24 :=
  eight_and_twenty_four d hd r hr
""")
    report = run(["lean", "-j1", "AlterClassification.lean"], tmp, env, reject=True)
    for line, reasons in [
        (6, ("Type mismatch", "d = 8 ∨ d = 24", "d = 8 ∨ d = 16")),
        (8, ("16 = 8 ∨ 16 = 24", "is false")),
        (11, ("Application type mismatch", "2 ≤ d", "3 ≤ d")),
        (14, ("Application type mismatch", "0 ≤ r", "0 < r")),
    ]:
        m = re.search(
            rf"^AlterClassification.lean:{line}:\d+: error:.*?(?=^AlterClassification.lean:|\Z)",
            report,
            re.M | re.S,
        )
        require(m and all(t in m[0] for t in reasons), report)
        print("REJECT classification mutation at line", line, flush=True)
    print(
        "PASS density classification for all d >= 3 and r > 0, strict gap and definition audit",
        flush=True,
    )


def check_full(tmp, env):
    (tmp / "AlterFull.lean").write_text("""import FullClassification
open Sharpness.Packing Sharpness.Packing.Rigidity MeasureTheory
open scoped Real
example (r : ℝ) (hr : 0 < r) :
    density 16 r = ENNReal.ofReal (LP 16 r) :=
  (full_classification 16 (by decide) r hr).2.1.mpr (by decide +kernel)
example (S : Set (Space 8)) :
    (Separated 1 S ∧ upper S = ENNReal.ofReal (LP 8 1)) ↔
      (8 = 8 ∨ 8 = 24) ∧ Shape 1 S :=
  (sharp_configurations 8 (by decide) 1 one_pos S).1
example (S : Set (Space 24)) :
    Volume.Realized 2 0 S ↔ (24 = 8 ∨ 24 = 24) ∧ Shape 2 S :=
  (sharp_configurations 24 (by decide) 2 (by norm_num) S).2
example : Set.ncard {x : Space 24 | x ∈ (model 24 : Set (Space 24)) ∧ ‖x‖ = 2} = 196559 :=
  model_shell_card
example : SpherePackingConstant 8 = ENNReal.ofReal (π^4 / 385) :=
  Volume.native_eight
example : Identifies 16 :=
  identifies (by decide +kernel)
""")
    log = run(["lean", "-j1", "AlterFull.lean"], tmp, env, reject=True)
    for line, reasons in [
        (6, ("16 = 8 ∨ 16 = 24", "is false")),
        (10, ("Type mismatch", "PeriodLattice S", "sharp_configurations")),
        (13, ("Type mismatch", "Volume.Realized 2 (LP 24 2)", "Volume.Realized 2 0")),
        (15, ("Type mismatch", "196560", "196559")),
        (17, ("Type mismatch", "384", "385")),
        (19, ("16 = 8 ∨ 16 = 24", "is false")),
    ]:
        block = re.search(
            rf"^AlterFull\.lean:{line}:\d+: error:.*?(?=^AlterFull\.lean:|\Z)", log, re.M | re.S
        )
        require(block and all(t in block[0] for t in reasons), log)
        print("REJECT full theorem mutation at line", line, flush=True)
    (tmp / "AlterStability.lean").write_text("""import StbWitness
open Filter Sharpness Sharpness.Packing Sharpness.Packing.Rigidity Sharpness.Packing.Stability
example (s : Set (Space 24)) (hs : Separated 2 s)
    (hu : upper s = ENNReal.ofReal (LP 24 2)) :
    ∃ x ∈ s, Fits 2 1 0 (viewed x s) :=
  in_every_maximizer (by decide) (by norm_num) hs hu one_pos one_pos
example (d : ℕ) (hd : 3 ≤ d) (r ε T : ℝ) (hr : 0 < r) (he : 0 < ε) (ht : 0 < T) :
    ∃ a : ℝ, 0 < a ∧ a < LP d r ∧ ∀ᶠ R : ℝ in Filter.atTop,
      ∀ S : Set (Space d), Separated r S → a * vol d R < number S R →
      ∀ t : Finset (Space d), (t : Set (Space d)) ⊆ S ∩ Metric.ball 0 R →
      (∀ x ∈ t, ¬ Fits r T ε (viewed x S)) → (t.card:ℝ) < 0 * number S R :=
  local_stability hd hr ht he one_pos
""")
    log = run(["lean", "-j1", "AlterStability.lean"], tmp, env, reject=True)
    for line, reason in [(6, "in_every_maximizer"), (12, "local_stability")]:
        block = re.search(
            rf"^AlterStability[.]lean:{line}:\d+: error: Application type mismatch.*?(?=^AlterStability[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and "0 < 0" in block[0] and reason in block[0], log)
        print("REJECT stability mutation at line", line, flush=True)
    (tmp / "AlterVerified.lean").write_text("""import Verified
open Filter Sharpness Sharpness.Packing Sharpness.Packing.Rigidity Sharpness.Packing.Stability
example (d : ℕ) (hd : 0 < d) (hm : 8 ∣ d) (r : ℝ) (hr : 0 < r) :
    (2 * ((d/24+2 : ℕ) : ℝ) / r^2)^(d/2) ≤ LP d r :=
  (independent_bound d hd hm r hr).1
example (S : Set (Space 8)) (hs : Separated 1 S) (hu : upper S = ENNReal.ofReal (LP 8 1)) :
    ∀ e : Orth 8, ∀ T ε : ℝ, 0 < T → 0 < ε → ∀ B : ℝ,
      ∃ x ∈ S, B < ‖x‖ ∧ Close T ε (copy 1 e) (viewed x S) :=
  one_orientation (by decide) one_pos hs hu
example (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    Audit.packingValue d r = ENNReal.ofReal (Audit.fourierValue d r) ↔ d = 8 ∨ d = 16 :=
  (classification_complete d hd r hr).2.2.1
""")
    log = run(["lean", "-j1", "AlterVerified.lean"], tmp, env, reject=True)
    for line, reasons in [
        (5, ("independent_bound", "d / 24 + 1", "d / 24 + 2")),
        (9, ("one_orientation", "∃ e", "∀ (e : Orth 8)")),
        (12, ("classification_complete", "d = 8 ∨ d = 24", "d = 8 ∨ d = 16")),
    ]:
        block = re.search(
            rf"^AlterVerified[.]lean:{line}:\d+: error: Type mismatch.*?(?=^AlterVerified[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and all(t in block[0] for t in reasons), log)
        print("REJECT endpoint mutation at line", line, flush=True)
    (tmp / "AlterBroad.lean").write_text("""import BroadClassification
import LpoPoint
open Sharpness.Packing Sharpness.Packing.Extension
open scoped FourierTransform
example (f : Space 8 → ℂ) (h : Test 1 f) :
    LP 8 1 * (𝓕 f 0).re < (f 0).re :=
  h.bound one_pos
example : LP 16 1 ∈ quotients 16 2 :=
  attained (d:=16) (r:=1) (by decide) one_pos
example : ∃ f : Space 16 → ℂ, Test 1 f ∧
    density 16 1 = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re) :=
  eight_test
example : density 24 1 < ENNReal.ofReal (optimum 24 1) :=
  Sharpness.Packing.Extension.strict_sixteen
example : ∃ g : Space 8 → ℂ, Continuous g ∧ (∀ x, (g x).im = 0) ∧
    (∀ x, 1 ≤ ‖x‖ → (g x).re ≤ 0) ∧ (∀ w, (𝓕 g w).im = 0) ∧
    (∀ w, 0 ≤ (𝓕 g w).re) ∧ 0 < (𝓕 g 0).re ∧ (g 0).re / (𝓕 g 0).re = -1 :=
  arbitrary_ratio (d:=8) (r:=1) (by decide) one_pos (-1)
""")
    log = run(["lean", "-j1", "AlterBroad.lean"], tmp, env, reject=True)
    for line, reasons in [
        (7, ("Test.bound", "≤ (f 0).re", "< (f 0).re")),
        (9, ("attained", "quotients 16 1", "quotients 16 2")),
        (12, ("eight_test", "density 8 1", "density 16 1")),
        (14, ("strict_sixteen", "optimum 16 1", "optimum 24 1")),
        (18, ("arbitrary_ratio", "Integrable g", "Continuous g")),
    ]:
        block = re.search(
            rf"^AlterBroad[.]lean:{line}:\d+: error: Type mismatch.*?(?=^AlterBroad[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and all(t in block[0] for t in reasons), log)
        print("REJECT continuous test mutation at line", line, flush=True)
    print("PASS extended classification, minimum and regularity controls", flush=True)
    (tmp / "AlterInside.lean").write_text("""import InsidePacking
open Sharpness.Packing Sharpness.Packing.Stability
open scoped Pointwise
example (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (S : Set (Space d)) (hs : Separated r S) (hu : upper S = ENNReal.ofReal (LP d r)) :
    Inside (unitRadius d) S :=
  inside_maximizer hd hr hs hu
example (d : ℕ) (hd : 3 ≤ d) (S : Set (Space d)) (hs : Separated (unitRadius d) S)
    (hu : upper S = 1) : Inside (unitRadius d + 1) S :=
  inside_normalized hd hs hu
example (S : Set (Space 24)) : ¬ Inside (unitRadius 24) S :=
  no_sixteen_inside S
example (S : Set (Space 8)) (h : Inside (unitRadius 8) S) : Patches 8 1 :=
  h.patches (unitRadius_pos 8)
""")
    log = run(["lean", "-j1", "AlterInside.lean"], tmp, env, reject=True)
    for line, reasons in [
        (7, ("inside_maximizer", "unitRadius d / r", "Inside (unitRadius d) S")),
        (10, ("inside_normalized", "unitRadius d + 1")),
        (12, ("no_sixteen_inside", "Space 16", "Space 24")),
        (14, ("Inside.patches", "0 < unitRadius 8", "0 < 1")),
    ]:
        block = re.search(
            rf"^AlterInside[.]lean:{line}:\d+: error: (?:Application type|Type) mismatch.*?(?=^AlterInside[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and all(t in block[0] for t in reasons), log)
        print("REJECT sample mutation at line", line, flush=True)
    print("PASS patches in the original configuration and their controls", flush=True)
    (tmp / "AlterPair.lean").write_text("""import SharpPair
open Sharpness.Packing
open Sharpness.Packing.Extension Sharpness.Packing.Stability Sharpness.Packing.Rigidity
open scoped FourierTransform Pointwise

example : (∃ (S : Set (Space 16)) (f : Space 16 → ℂ), Separated 1 S ∧ Test 1 f ∧
    upper S = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re)) ↔ 16 = 8 ∨ 16 = 16 :=
  sharp_pair_exists 16 (by decide) 1 one_pos

example : density 24 1 < ENNReal.ofReal (LP 24 1) :=
  (theorem_8_and_24 24 (by decide) 1 one_pos).2.1

example (f : Space 8 → ℂ) (S : Set (Space 8)) (hs : Separated 1 S) (hf : Test 1 f)
    (he : upper S = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re)) :
    Inside (2 * unitRadius 8) ((unitRadius 8/1) • S) :=
  ((sharp_pair_iff (by decide) one_pos hs hf).mp he).2.2.2

example : ∃ (f : Space 8 → ℂ) (A B : Set (Space 8)),
    Test 1 f ∧ (f 0).re / (𝓕 f 0).re = LP 8 1 ∧
    Separated 1 A ∧ Shape 1 A ∧ PeriodLattice A ∧
    Separated 1 B ∧ ¬ Shape 1 B ∧ PeriodLattice B ∧
    upper A = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re) ∧ upper B = upper A :=
  two_packing_witnesses (Or.inl rfl) one_pos
""")
    log = run(["lean", "-j1", "AlterPair.lean"], tmp, env, reject=True)
    for line, reasons in [
        (8, ("sharp_pair_exists", "16 = 8 ∨ 16 = 24", "16 = 8 ∨ 16 = 16")),
        (11, ("theorem_8_and_24", "density 24 1 ≤", "density 24 1 <")),
        (16, ("sharp_pair_iff", "Inside (unitRadius 8)", "Inside (2 * unitRadius 8)")),
        (23, ("two_packing_witnesses", "¬PeriodLattice B", "¬Shape 1 B ∧ PeriodLattice B")),
    ]:
        block = re.search(
            rf"^AlterPair[.]lean:{line}:\d+: error: Type mismatch.*?(?=^AlterPair[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and all(t in block[0] for t in reasons), log)
        print("REJECT sharp pair mutation at line", line, flush=True)
    print("PASS sharp pair controls", flush=True)
    (tmp / "AlterZero.lean").write_text("""import ZeroControl
open Sharpness

example : LowerDensity (fun _ => (0 : ℂ)) 1 :=
  zero_threshold_control.1

example : ¬ LowerDensity (fun _ => (0 : ℂ)) 0 :=
  no_constant_density 0 (le_refl 0)
""")
    log = run(["lean", "-j1", "AlterZero.lean"], tmp, env, reject=True)
    for line, problem, reasons in [
        (
            5,
            "Type mismatch",
            (
                "zero_threshold_control.left",
                "LowerDensity (fun x => 0) 0",
                "LowerDensity (fun x => 0) 1",
            ),
        ),
        (8, "Application type mismatch", ("no_constant_density", "le_refl 0", "0 ≤ 0", "0 < 0")),
    ]:
        block = re.search(
            rf"^AlterZero[.]lean:{line}:\d+: error: {problem}.*?(?=^AlterZero[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and all(t in block[0] for t in reasons), log)
        print("REJECT zero count boundary at line", line, flush=True)
    (tmp / "AlterClass.lean").write_text("""import TestClasses
open Sharpness Sharpness.Packing Sharpness.Packing.Extension
open scoped SchwartzMap
example : ∃ f : 𝓢(Space 8, ℂ), HalfMass.Feasible f 1 ∧ cost f = 15 :=
  concrete_schwartz.1
example : ∃ g : 𝓢(Space 24, ℂ), HalfMass.Feasible g 1 ∧ cost g = 1 :=
  concrete_schwartz.2
example : Intermediate 1 (∅ : Set (Space 8 → ℂ)) :=
  schwartz_intermediate 8 1
example : IsLeast (HalfMass.Ratios (Space 8) 1) (LP 8 2) :=
  schwartz_minimum (d:=8) (Or.inl rfl) one_pos
example : density 8 1 = ENNReal.ofReal (sInf (costsOf (schwartzTests 8 1))) ↔ 8 = 16 ∨ 8 = 24 :=
  ((schwartz_intermediate 8 1).classification (by decide) one_pos).1
""")
    log = run(["lean", "-j1", "AlterClass.lean"], tmp, env, reject=True)
    for line, reasons in [
        (5, ("concrete_schwartz.left", "cost f = 16", "cost f = 15")),
        (7, ("concrete_schwartz.right", "Feasible g 2", "Feasible g 1")),
        (9, ("schwartz_intermediate", "schwartzTests 8 1", "Intermediate 1 ∅")),
        (11, ("schwartz_minimum", "LP 8 1", "LP 8 2")),
        (13, ("Intermediate.classification", "8 = 8 ∨ 8 = 24", "8 = 16 ∨ 8 = 24")),
    ]:
        block = re.search(
            rf"^AlterClass[.]lean:{line}:\d+: error: Type mismatch.*?(?=^AlterClass[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and all(t in block[0] for t in reasons), log)
        print("REJECT test class mutation at line", line, flush=True)
    print("PASS cutoff, uniform finite stability, fixed orientation and nonvacuity", flush=True)
    print(
        "PASS full classification with periodic and stationary rigidity, models and logical controls",
        flush=True,
    )


def supplement(tmp, env):
    (tmp / "AlterSupplement.lean").write_text("""import CRT30
import Dyadic
import SharpBounds
import SharpRanks
import Sharpness
import RawEight
open Sharpness.Dyadic SharpRanks SharpBounds
example : CRT30.bounds 3 5 = [6,11,16,17] := CRT30.bounds35
example : good 1 1 1 1 1 ⟨1,1,1,1,0⟩ := concrete
example : (315:Rat)/100 < πlo := machin.1
example : certificate 5 inverse16 (rows 16 2) 3110401 := terminal16
example : ¬ Sharpness.Motif.Paired Sharpness.Motif.sample := Sharpness.Motif.paired_sample
example : Sharpness.Packing.MagicBridge.RawTest 8 2 := Sharpness.Packing.MagicBridge.raw_eight_alone
""")
    log = run(["lean", "-j1", "AlterSupplement.lean"], tmp, env, reject=True)
    for line, reason in enumerate(
        ["bounds35", "concrete", "machin", "terminal16", "paired_sample", "raw_eight_alone"], 8
    ):
        block = re.search(
            rf"^AlterSupplement[.]lean:{line}:\d+: error: Type mismatch.*?(?=^AlterSupplement[.]lean:|\Z)",
            log,
            re.M | re.S,
        )
        require(block and reason in block[0], log)
        print("REJECT supplement", reason)


def exercise(sources, objects, env):
    with tempfile.TemporaryDirectory(prefix="controls-") as directory:
        tmp = Path(directory)
        (tmp / "Sharpness").mkdir()
        for f in ["Sharpness/Theta32.lean", "Sharpness/CEProbe.lean", "CheckedChain.lean"]:
            shutil.copyfile(sources / f, tmp / f)
        base_controls(tmp, env, objects)
        run_extra(tmp, env)
        dual_controls(tmp, env)
        check_geometry(tmp, env)
        joint_controls(tmp, env)
        check_full(tmp, env)
        supplement(tmp, env)
        require(OBSERVED == REQUIRED, "Incomplete mutation coverage")
        print(
            "PASS",
            len(OBSERVED),
            "Lean mutation groups,",
            sum(OBSERVED.values()),
            "diagnostics",
            flush=True,
        )
