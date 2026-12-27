import GeoWalk

/-! Quantitative descent toward any target, without assuming connectivity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Boundary
variable {δ B : ℝ} {t : Finset (Space d)}

def reach (r δ : ℝ) := (r^2+1)/δ

theorem toward (hc : ContactGeometry r f δ) (p : ContactPatch r R a f s)
    (hx : x ∈ s) (hi : x ∈ ball (0 : Space d) (R-r-δ)) (z : Space d)
    (hz : reach r δ < dist x z) :
    ∃ y ∈ s, dist x y = r ∧ (dist y z)^2 + 1 < (dist x z)^2 := by
  have hδ := hc.positive
  have hpos : 0 < reach r δ := by unfold reach;positivity
  have hw : 0 < ‖z-x‖ := by rw [← dist_eq_norm,dist_comm];exact hpos.trans hz
  let v := ‖z-x‖⁻¹ • (z-x)
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖z-x‖⁻¹ • (z-x) from rfl,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_norm,inv_mul_cancel₀ hw.ne']
  obtain ⟨y,hy,hxy,hlt⟩ := hc.inward _ _ _ p x hx hi v hv
  refine ⟨y,hy,hxy,?_⟩
  have hinner : δ/2*‖z-x‖ < ⟪z-x,y-x⟫ := by
    dsimp only [v] at hlt
    rw [real_inner_smul_left,inv_mul_eq_div,lt_div_iff₀ hw] at hlt
    exact hlt
  rw [dist_comm x z,dist_eq_norm,reach,div_lt_iff₀ hδ] at hz
  have hyx : ‖y-x‖ = r := by rw [← dist_eq_norm,dist_comm,hxy]
  rw [dist_comm y z,dist_eq_norm,show z-y = (z-x)-(y-x) by abel,
    norm_sub_sq_real,hyx,dist_comm x z,dist_eq_norm]
  linarith only [hz,hinner]

theorem descend (hr : 0 < r) (hc : ContactGeometry r f δ) (p : ContactPatch r R a f s)
    (z : Space d) (m : ℕ)
    (hx : x ∈ s) (hi : x ∈ ball (0 : Space d) (R-r-δ-m*r))
    (hl : (dist x z)^2 ≤ m) :
    ∃ y, Walk r s x m y ∧ dist z y ≤ reach r δ := by
  have hδ := hc.positive
  have hpos : 0 < reach r δ := by unfold reach;positivity
  induction m generalizing x with
  | zero =>
    refine ⟨x,.start hx,?_⟩
    rw [Nat.cast_zero] at hl
    rw [dist_comm]
    nlinarith
  | succ m ih =>
    rw [Nat.cast_succ] at hl hi
    rcases le_or_gt (dist x z) (reach r δ) with h|h
    · exact ⟨x,(Walk.start hx).lengthen (Nat.zero_le _),by rwa [dist_comm]⟩
    obtain ⟨y,hy,hxy,hh⟩ := toward hc p hx
      (ball_subset_ball (sub_le_self _ (by positivity)) hi) z h
    have hy' : y ∈ ball (0 : Space d) (R-r-δ-m*r) := by
      rw [mem_ball] at hi ⊢
      linarith only [hi,hxy,dist_triangle_left y 0 x,dist_comm y x,dist_comm 0 x]
    obtain ⟨w,hw,hzw⟩ := ih hy hy' (by linarith only [hl,hh])
    have h1 : Walk r s x 1 y := (Walk.start hx).step hy (Or.inr hxy)
    exact ⟨w,by rw [add_comm m 1];exact h1.join hw,hzw⟩

#print axioms toward
#print axioms descend
end Boundary
end Sharpness.Packing
