import FitImprove

/-! A local matching is an exact map of contact edges harmonic at interior vertices. -/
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

structure Link (P : Params) (s : Finset (Space d)) (f : Space d → Space d)
    (c : Space d) (R : ℝ) : Prop where
  good : Good P s c R
  harmonic : Harmonic P.r s f c R
  lengths : ∀ x ∈ s, ∀ y ∈ s, dist x y = P.r → dist (f x) (f y) = P.r

theorem Link.mono (h : Link P s f c R) (hpc : dist p c + L ≤ R) : Link P s f p L :=
  ⟨h.good.mono hpc,fun _ hx => h.harmonic _ (window_mono hpc hx),h.lengths⟩

structure Motion (d : ℕ) where
  O : Orth d
  b : Space d

instance : CoeFun (Motion d) (fun _ => Space d → Space d) := ⟨fun T x => T.O x + T.b⟩

def Fits (s : Finset (Space d)) (f : Space d → Space d) (p : Space d) (R : ℝ)
    (T : Motion d) (q : ℝ) : Prop := ∀ x ∈ window s p R, dist (f x) (T x) ≤ q

namespace Motion
variable (T : Motion d)

def displ (f : Space d → Space d) (q : ℝ) (x : Space d) :=
  q⁻¹ • (T.O.symm (f x - T.b) - x)

theorem disp_sub (f : Space d → Space d) (q : ℝ) (x y : Space d) :
    T.displ f q x - T.displ f q y =
      q⁻¹ • (T.O.symm (f x - f y) - (x-y)) := by
  unfold displ
  rw [← smul_sub,sub_sub_sub_comm,← map_sub,sub_sub_sub_cancel_right]

theorem disp_bound (hq : 0 < q) (hf : dist (f x) (T x) ≤ q) :
    ‖T.displ f q x‖ ≤ 1 := by
  rw [displ,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hq,inv_mul_eq_div,
    div_le_one hq,← T.O.norm_map (T.O.symm _ - _),map_sub,T.O.apply_symm_apply,
    sub_sub,add_comm T.b,← dist_eq_norm]
  exact hf

theorem disp_harmonic (h : Link P s f c R) (q : ℝ) :
    Harmonic P.r s (T.displ f q) c R := by
  intro x hx
  have hb := h.good.balance x hx
  have hh := h.harmonic x hx
  unfold HarmonicAt at *
  simp only [id_eq] at hb
  simp only [disp_sub,← smul_sum,sum_sub_distrib,← map_sum,hh,hb,map_zero,sub_self,smul_zero]

theorem disp_exact (h : Link P s f c R) (hq : 0 < q)
    (hx : x ∈ s) (hy : y ∈ s) (he : dist x y = P.r) :
    ⟪T.displ f q x-T.displ f q y,x-y⟫ + (q/2)*‖T.displ f q x-T.displ f q y‖^2 = 0 := by
  have h₁ : ‖x-y + q • (T.displ f q x - T.displ f q y)‖ = ‖x-y‖ := by
    rw [disp_sub,smul_inv_smul₀ hq.ne',add_sub_cancel,T.O.symm.norm_map,
      ← dist_eq_norm,← dist_eq_norm,h.lengths _ hx _ hy he,he]
  have h₂ := congrArg (fun t : ℝ => t^2) h₁
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hq,
    real_inner_comm] at h₂
  apply (mul_eq_zero.mp (show 2*q*(⟪T.displ f q x-T.displ f q y,x-y⟫ +
      q/2 * ‖T.displ f q x-T.displ f q y‖^2) = 0 by linarith only [h₂])).resolve_left
  positivity

#print axioms disp_exact
#print axioms disp_harmonic
end Motion
end Sharpness.Packing.Rigid
