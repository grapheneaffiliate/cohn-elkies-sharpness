import FitOverlap

/-! Local compatibility can be chained along a straight segment of real centers. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

open RigidPair
variable {q ε a : ℝ} {f : Space d → Space d}

theorem take_step (ha : 0 ≤ a) (h : a ≤ dist p c) :
    ∃ m : Space d, dist p m = a ∧ dist m c = dist p c-a := by
  rcases eq_or_ne (dist p c) 0 with he|he
  · exact ⟨p,by rw [dist_self];linarith,by linarith⟩
  have hp := lt_of_le_of_ne dist_nonneg (Ne.symm he)
  let t := a / dist p c
  have ht : 0 ≤ t := div_nonneg ha hp.le
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hp).mpr h)
  have hh : t * dist p c = a := div_mul_cancel₀ a he
  refine ⟨p-t • (p-c),?_,?_⟩
  · rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,← dist_eq_norm,hh]
  rw [dist_eq_norm,show p-t • (p-c)-c=(1-t) • (p-c) by module,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg ht',← dist_eq_norm,sub_mul,one_mul,hh]

theorem midpoint_step (hL : 0 ≤ L) (h : dist p c ≤ R + L) (hr : 0 ≤ R) :
    ∃ m : Space d, dist p m ≤ L ∧ dist m c ≤ R := by
  rcases le_total L (dist p c) with h₁|h₁
  · obtain ⟨m,hm,hm'⟩ := take_step hL h₁
    exact ⟨m,hm.le,by linarith⟩
  exact ⟨c,h₁,by simpa⟩

variable {T U : Motion d}

theorem overlap (hL : 8*P.r ≤ L) (g : Good P s c (2*L)) (h : dist p c ≤ L)
    (hT : Fits s f c (4*L) T q) (hU : Fits s f p (4*L) U q)
    (hz : dist z c ≤ B*L) :
    dist (T z) (U z) ≤ (10+8*B)*q := by
  have hr := P.hr
  have he : ∀ x ∈ window s c (2*L), dist (T x) (U x) ≤ 2*q := by
    intro x hx
    have ht := hT x (window_mono (by rw [dist_self];linarith) hx)
    have hu := hU x (window_mono (by rw [dist_comm];linarith) hx)
    linarith only [dist_triangle (T x) (f x) (U x),dist_comm (T x) (f x),ht,hu]
  have hD := Motion.overlap_slope hL g he
  obtain ⟨x,hx,hx'⟩ := g.cover c (by rw [mem_ball,dist_self];linarith)
  have h₁ := he x (in_window.mpr ⟨hx,by rw [dist_comm];linarith⟩)
  have h₂ : dist z x ≤ (B+1)*L := by linarith [dist_triangle z c x]
  have h₃ : 0 ≤ B+1 := nonneg_of_mul_nonneg_left (dist_nonneg.trans h₂) (by linarith)
  linarith only [Motion.extrapolate T U z x,h₁,
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg (Motion.linearDiff T U)),
    mul_le_mul_of_nonneg_left hD h₃]

#print axioms overlap
#print axioms take_step
end Sharpness.Packing.Rigid
