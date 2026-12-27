import CirRational

/-! The complete expansion at every rational frequency with a real displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

def mode (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d) (h : ℤ)
    (q : ℕ) [NeZero q] (R β : ℝ) (ξ : Space d) :=
  𝓕 (gaussian (param a R β q) : Space d → ℂ) ξ *
    (chi h q (Q a x) * chi 1 q ⟪ξ,x⟫) * gaussSum B a x h q ξ

theorem mode_norm (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d) (h : ℤ)
    (q : ℕ) [NeZero q] (R β : ℝ) (ξ : Space d) :
    ‖mode B a x h q R β ξ‖ =
      ‖𝓕 (gaussian (param a R β q) : Space d → ℂ) ξ‖ * ‖gaussSum B a x h q ξ‖ := by
  simp only [mode,norm_mul,chi_norm,mul_one]

theorem complex_poisson (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]
    {b : ℂ} (hb : 0 < b.re) (x : Space d) :
    HasSum (fun i : dual L => 𝓕 (gaussian b : Space d → ℂ) (i:Space d) *
        phase (-(i:Space d)) x)
      ((ZLattice.covolume L volume : ℂ) * ∑' y : L, gaussian b ((y:Space d)+x)) := by
  have hs := gaussian_fourier_summable (dual L) b hb
  rw [poisson L (gaussian_integrable d b hb) (gaussian_periodization_continuous L b hb) hs x]
  apply Summable.hasSum
  apply Summable.of_norm_bounded hs.norm
  intro i
  rw [norm_mul,phase_unit,mul_one]

theorem expansion (hs : Sieve (lattice B) a x n K) (hR : 0 < R)
    (h : ℤ) (q : ℕ) [NeZero q] (β : ℝ) :
    HasSum (fun i : dual (lattice B) => mode B a x h q R β i)
      ((ZLattice.covolume (lattice B) volume : ℂ) *
        theta (lattice B) a x R (h/(q:ℝ)+β)) := by
  rw [theta_split hs hR,mul_sum]
  let b := param a R β q
  let c (u : Residues d q) := chi h q (Q a (x+lift B u))
  let z (u : Residues d q) := part q (x+lift B u)
  let F (u : Residues d q) (i : dual (lattice B)) :=
    c u * (𝓕 (gaussian b : Space d → ℂ) (i:Space d) * phase (-(i:Space d)) (z u))
  have ht (u : Residues d q) (_ : u ∈ Finset.univ) : Summable (F u) :=
    ((complex_poisson (lattice B) (param_pos hs.form.pos hR β q) (z u)).mul_left (c u)).summable
  have hm (i : dual (lattice B)) : mode B a x h q R β i = ∑ u, F u i := by
    rw [mode,gaussSum,mul_sum]
    apply sum_congr rfl
    intro u _
    dsimp only [F,c,z,b,finiteTwist]
    rw [mul_assoc,← separated_phase]
    ring
  simp_rw [hm]
  refine (summable_sum ht).hasSum_iff.mpr ?_
  rw [Summable.tsum_finsetSum ht]
  apply sum_congr rfl
  intro u _
  have hu := ((complex_poisson (lattice B) (param_pos hs.form.pos hR β q)
    (z u)).mul_left (c u)).tsum_eq
  exact hu.trans (mul_left_comm _ _ _)

#print axioms mode_norm
#print axioms complex_poisson
#print axioms expansion
end Sharpness.Packing.Periodic.Circle
