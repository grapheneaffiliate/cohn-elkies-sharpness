import PerLive
import PerTone

/-! The squared motif amplitude has the difference frequencies with their full multiplicity. -/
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

def power (s : Finset (Space d)) (x : Space d) := ‖amp s x‖^2

theorem phase_sub (w x y : Space d) : phase w (x-y) = phase w x * conj (phase w y) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    inner_sub_right, mul_sub, Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

theorem power_eq (s : Finset (Space d)) (x : Space d) :
    (power s x : ℂ) = ∑ i : s × s, phase x (i.1.val-i.2.val) := by
  classical
  rw [power,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,amp,map_sum]
  rw [Fintype.sum_prod_type,mul_comm,sum_mul]
  simp only [phase_sub]
  have he (g : Space d → ℂ) : (∑ i : s, g i) = ∑ i ∈ s, g i := s.sum_attach g
  simp_rw [mul_sum]
  rw [← he (fun p => ∑ q ∈ s, phase x p * conj (phase x q))]
  exact sum_congr rfl fun i _ => (he _).symm

variable [NeZero n]

theorem Reps.power_dft {u : Space d} (h : Reps (mult L n) X s) (hl : hullZ X ≤ L)
    (hw : w ∈ dual L)
    (hm : ∀ y ∈ differences X, addOrderOf (coord n ⟪w,y⟫) ≤ m)
    (k : ZMod n) (hk : m < addOrderOf k) :
    ZMod.dft (fun j : ZMod n => (power s (part n (u+j.val • w)) : ℂ)) k = 0 := by
  let diff (i : s × s) := i.1.val-i.2.val
  have hd (i : s × s) : diff i ∈ differences X :=
    ⟨_,h.sub i.1.property,_,h.sub i.2.property,rfl⟩
  let c (i : s × s) := phase (part n u) (diff i)
  let F (i : s × s) := coord n ⟪w,diff i⟫
  refine sparse_dft _ F c (fun j => ?_) (fun i _ => hm _ (hd i)) k hk
  rw [power_eq]
  have he (i : s × s) :
      ZMod.stdAddChar (-(F i*j))*c i = phase (part n (u+j.val • w)) (diff i) := by
    unfold F c
    rw [part_add,phase_add_left,mul_comm]
    rw [phase_coord_scalar (dual_pair hw (hl (Submodule.subset_span (hd i))))]
  simp_rw [he]
  exact hasSum_fintype _

#print axioms power_eq
#print axioms Reps.power_dft
end Sharpness.Packing.Periodic
