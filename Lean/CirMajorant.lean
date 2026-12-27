import CirTwistedBound

/-! Uniform Gaussian majorant for all nonzero modes when the width is bounded. -/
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

theorem exp_weight_bounded (ht : 0 ≤ t) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x^t * Real.exp (-b*x) ≤ C := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero t b hb).eventually (gt_mem_nhds one_pos))
  refine ⟨max 1 ((max 1 R)^t),lt_max_of_lt_left one_pos,fun x hx => ?_⟩
  rcases le_total R x with h|h
  · exact (hR x h).le.trans (le_max_left _ _)
  have hh := Real.exp_le_one_iff.mpr (show -b*x ≤ 0 by nlinarith)
  exact le_trans (mul_le_of_le_one_right (by positivity) hh)
    ((Real.rpow_le_rpow hx.le (le_max_of_le_right h) ht).trans (le_max_right _ _))

theorem exponent_split {H δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (ht : 0 < t) (htH : t ≤ H) (hr : δ ≤ r) :
    -(b/t^2*r^2) ≤ -(b*δ^2/(2*H))*t⁻¹ + -(b/(2*H^2)*r^2) := by
  have hH := ht.trans_le htH
  have h1 : b*δ^2/(2*H)*t⁻¹ ≤ b/t^2*r^2/2 := by
    field_simp
    nlinarith only [mul_le_mul htH (pow_le_pow_left₀ hδ.le hr 2) (sq_nonneg δ) hH.le]
  have h2 : b/(2*H^2)*r^2 ≤ b/t^2*r^2/2 := by
    have hr' := hδ.trans_le hr
    field_simp
    nlinarith
  linarith

theorem uniform_majorant (L : Submodule ℤ (Space d)) [DiscreteTopology L] {H : ℝ}
    (hH : 0 < H) (hb : 0 < b) :
    ∃ F : L → ℝ, Summable F ∧ (∀ u, 0 ≤ F u) ∧
      ∀ t : ℝ, 0 < t → t ≤ H → ∀ u : L, u ≠ 0 →
        t^(-nu d) * Real.exp (-(b/t^2 * ‖(u:Space d)‖^2)) ≤ F u := by
  obtain ⟨δ,hδ,hs⟩ := positive_spacing L
  have hv : 0 ≤ nu d := by unfold nu;positivity
  obtain ⟨C,hC,h⟩ := exp_weight_bounded hv (by positivity : 0 < b*δ^2/(2*H))
  refine ⟨_,(gaussian_lattice_real L (b/(2*H^2)) (by positivity)).mul_left C,
    fun _ => by positivity,fun t ht htH u hu => ?_⟩
  have hu' : δ ≤ ‖(u:Space d)‖ := by
    rw [← dist_zero_right]
    exact hs u.property L.zero_mem (fun he => hu (Subtype.ext he))
  have hl := Real.exp_le_exp.mpr (exponent_split hb hδ ht htH hu')
  rw [Real.exp_add] at hl
  rw [Real.rpow_neg ht.le,← Real.inv_rpow ht.le]
  exact le_trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (t⁻¹)^nu d))
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (h _ (by positivity)) (by positivity))

#print axioms exp_weight_bounded
#print axioms exponent_split
#print axioms uniform_majorant
end Sharpness.Packing.Periodic.Circle
