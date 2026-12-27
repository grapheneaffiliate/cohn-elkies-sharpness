import FitResidual

/-! A single small ball on which every contact has controlled error. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable {Y : State d P} {i : Ix} {u v : Space d}

theorem pocket {T b : ℝ} (hT : 0 < T) (hL : 12*T ≤ L) (hb : 0 ≤ b)
    {F : Space d → ℝ} (hn : ∀ x, 0 ≤ F x)
    (he : ∑ x ∈ window s c (L/6), F x ≤ b * L^d) :
    ∃ t ∈ ball c (L/12), ∀ x ∈ window s t T, F x ≤ (12*T)^d * b := by
  classical
  have hp : 0 < L := by linarith
  by_contra! h
  let bad := (window s c (L/6)).filter (fun x => (12*T)^d*b < F x)
  have hc (t : Space d) (ht : t ∈ ball c (L/12)) : ∃ x ∈ bad, dist t x < T := by
    obtain ⟨x,hx,hx'⟩ := h t ht
    have hi : dist t c + T ≤ L/6 := by linarith only [hL,mem_ball.mp ht]
    exact ⟨x,mem_filter.mpr ⟨window_mono hi hx,hx'⟩,by
      rw [dist_comm];exact (in_window.mp hx).2⟩
  have hh := covering_count (I:=bad) hT (by positivity : 0 < L/12) id hc
  have hn' : bad.Nonempty := by
    obtain ⟨x,hx,_⟩ := hc _ (mem_ball_self (by positivity))
    exact ⟨x,hx⟩
  have h₁ : (bad.card:ℝ) * ((12*T)^d * b) < b*L^d := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_lt_sum_of_nonempty hn' (fun _ hx => (mem_filter.mp hx).2)).trans_le
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hn x)).trans he)
  rw [div_pow,div_le_iff₀ (by positivity)] at hh
  rw [mul_pow] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hh hb]

def C₄ (P : Params) (d : ℕ) := (12*P.T)^d * C₃ P d

theorem C₄pos (P : Params) (d : ℕ) : 0 < C₄ P d :=
  mul_pos (pow_pos (mul_pos (by norm_num) P.hT) d) (C₃pos _ _)

theorem clean (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2) (hL : 12*P.r ≤ length Y i)
    (hl : 1 ≤ length Y i) (ht : 12*P.T ≤ length Y i) :
    ∃ t ∈ ball Y.p (6*Y.R), ∀ x ∈ window Y.s t P.T, ∀ y ∈ Y.s, dist x y = P.r →
      ‖Y.R • (Y.w x-Y.w y) - A Y i z (x-y)‖^2 ≤ C₄ P d * bill Y i z := by
  let b := C₃ P d * bill Y i z
  let F := fun x => (length Y i)^2 * row P.r Y.s (rem Y i z) x
  have he : ∑ x ∈ window Y.s (center Y z) (length Y i/6), F x ≤ b * (length Y i)^d := by
    unfold F b
    rw [← mul_sum]
    exact (local_energy hh hz hL hl).trans_eq (by ring)
  obtain ⟨t,ht',hf⟩ := pocket P.hT ht (show 0 ≤ b from
    mul_nonneg (C₃pos P d).le (bill_nn Y i z)) (fun _ => mul_nonneg
      (sq_nonneg _) (row_nn _ _ _ _)) he
  have hroom := room (Y:=Y) hh hz
  have h₀ : t ∈ ball Y.p (6*Y.R) := mem_ball.mpr (by
    linarith only [hroom,mem_ball.mp ht',dist_triangle t (center Y z) Y.p,length_pos Y i])
  refine ⟨t,h₀,?_⟩
  intro x hx y hy he
  rw [← rem_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hsub : ‖rem Y i z x - rem Y i z y‖^2 ≤ row P.r Y.s (rem Y i z) x :=
    single_le_sum (f:=fun v => ‖rem Y i z x - rem Y i z v‖^2) (fun _ _ => sq_nonneg _)
      (mem_contacts.mpr ⟨hy,he⟩)
  refine (mul_le_mul_of_nonneg_left hsub (sq_nonneg _)).trans ((hf x hx).trans_eq ?_)
  unfold b C₄
  ring

#print axioms clean
end Tangent
end Sharpness.Packing.Rigid
