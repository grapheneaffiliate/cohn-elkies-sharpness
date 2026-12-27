import PerLive
import PerTone

/-! The character expansion along an integral line has bounded additive orders. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}

theorem sample_sum [DiscreteTopology L] [IsZLattice ℝ L]
    (s : Finset (Space d)) (φ : 𝓢(Space d,ℂ)) (z : Space d) :
    Summable (fun i : dual L => ft φ i * amp s (-(i:Space d)) * phase (-(i:Space d)) z) := by
  have ht (p : Space d) (_ : p ∈ s) := phase_sum (L:=L) φ (p+z)
  apply (summable_sum ht).congr
  intro i
  rw [amp,mul_sum,sum_mul]
  exact sum_congr rfl fun p _ => by rw [phase_add_right,mul_assoc]

variable [NeZero n]

theorem beam [DiscreteTopology L] [IsZLattice ℝ L]
    (s : Finset (Space d)) (φ : 𝓢(Space d,ℂ)) (p : Space d) (hy : y ∈ L)
    (h : ∀ u ∈ live L s n, addOrderOf (coord n ⟪y,u⟫) ≤ m)
    (k : ZMod n) (hk : m < addOrderOf k) :
    ZMod.dft (fun j : ZMod n => sample (mult L n) s φ (-(p+j.val • y))) k = 0 := by
  let J := mult L n
  let V := (ZLattice.covolume J volume : ℂ)
  have hv : V ≠ 0 := Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos J volume).ne'
  let F (i : dual J) := coord n ⟪n • (-(i:Space d)), -y⟫
  let c (i : dual J) := ft φ i * amp s (-(i:Space d)) * phase (-(i:Space d)) (-p)
  let f (j : ZMod n) := sample J s φ (-(p+j.val • y))
  change ZMod.dft f k = 0
  apply mul_left_cancel₀ hv
  rw [mul_zero,← smul_eq_mul,← Pi.smul_apply,← map_smul]
  apply sparse_dft (V • f) F c _ _ k hk
  · intro j
    let z := -(p+j.val • y)
    change HasSum _ ((ZLattice.covolume J volume : ℂ) * sample J s φ z)
    rw [motif_poisson]
    have he (i : dual J) := phase_coord
      (dual_pair (dual_mult.mp ((dual J).neg_mem i.property)) (L.neg_mem hy)) j
    refine (sample_sum (L:=J) s φ z).hasSum.congr_fun ?_
    intro i
    have hu := he i
    rw [part_nat] at hu
    dsimp only [c,F,z]
    rw [← hu,neg_add,smul_neg,phase_add_right]
    ring
  intro i hi
  have ha : amp s (-(i:Space d)) ≠ 0 := fun he => hi (by simp [c,he])
  have hu := active_iff.mp (show Active J s (-(i:Space d)) from
    ⟨(dual J).neg_mem i.property,ha⟩)
  obtain ⟨j,hj⟩ := dual_pair hu.1 hy
  have ha' := h _ hu
  rw [real_inner_comm,hj] at ha'
  unfold F
  rw [inner_neg_right,hj,← Int.cast_neg,coord_of_int,Int.cast_neg,addOrderOf_neg]
  rwa [coord_of_int] at ha'

#print axioms sample_sum
#print axioms beam
end Sharpness.Packing.Periodic
