import GeoStar

/-! Exact force balance and a uniform inward contact estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

theorem ContactPatch.balance (hd : 0 < d) (hr : 0 < r) (hf : IntegrableOptimizer r f)
    (hc : SimpleContact r f)
    (h : ContactPatch r R a f s) (hx : x ∈ s) (hi : x ∈ ball (0 : Space d) (R-r)) :
    ∑ y ∈ contacts r s x, (x-y) = 0 := by
  obtain ⟨m,hm,hD⟩ := hc.inward ⟨0,hd⟩
  let v := ∑ y ∈ contacts r s x, (x-y)
  have h₀ := h.local_min hr hf hx hi v
  have h₁ := h₀.hasDerivAt_eq_zero (HasDerivAt.fun_sum
    (A:=fun y t => (f (x+t • v-y)).re)
    (A':=fun y => m/r * ⟪x-y,v⟫)
    (fun y hy => contact_deriv hr hf hD (mem_contacts.mp hy).2 v))
  rw [← mul_sum,← sum_inner] at h₁
  have h₂ : ⟪v,v⟫ = 0 := (mul_eq_zero.mp h₁).resolve_left (div_ne_zero hm.ne hr.ne')
  exact inner_self_eq_zero.mp h₂

def Gap (r δ : ℝ) (s : Finset (Space d)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = r ∨ r + δ ≤ dist x y

theorem Angular.SimpleContact.uniform_gap (hc : SimpleContact r f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s → Gap r δ s := by
  obtain ⟨δ,hδ,h⟩ := separate hc
  refine ⟨δ,hδ,?_⟩
  intro R a s h' x hx y hy hne
  rw [dist_eq_norm]
  exact h _ (by rw [← dist_eq_norm];exact h'.sep hx hy hne) (h'.zeros _ hx _ hy hne)

theorem ContactPatch.progress {δ : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hf : IntegrableOptimizer r f)
    (h : ContactPatch r R a f s) (hg : Gap r δ s) (hx : x ∈ s)
    (hi : x ∈ ball (0 : Space d) (R-r-δ)) {u : Space d} (hu : ‖u‖ = 1) :
    ∃ y ∈ s, dist x y = r ∧ δ/2 < ⟪u,y-x⟫ := by
  classical
  let z := x + δ • u
  have hz : ‖z-x‖ = δ := by
    simp [z,norm_smul,hu,abs_of_pos hδ]
  have hin : z ∈ ball (0 : Space d) (R-r) := by
    rw [mem_ball] at hi ⊢
    have hzx : dist z x = δ := by rwa [dist_eq_norm]
    linarith only [hi,hzx,dist_triangle z x 0]
  have hpeak : (f (z-x)).re < 1 :=
    hf.strict_peak hr (norm_pos_iff.mp (hδ.trans_eq hz.symm))
  have hne : ∃ y ∈ s.erase x, dist z y < r := by
    by_contra! hno
    have hn := h.lower _ hin
    rw [← sum_erase_add _ _ hx] at hn
    have hl : ∑ y ∈ s.erase x, (f (z-y)).re ≤ 0 :=
      sum_nonpos fun y hy => hf.tail _ (by rw [← dist_eq_norm];exact hno y hy)
    linarith
  obtain ⟨y,hy,hzy⟩ := hne
  obtain ⟨hne',hy'⟩ := mem_erase.mp hy
  have hr' : dist x y = r := (hg _ hx _ hy' hne'.symm).resolve_right (by
    rw [← dist_eq_norm,dist_comm] at hz
    linarith only [hz,hzy,dist_triangle x z y])
  refine ⟨y,hy',hr',?_⟩
  have hs := (sq_lt_sq₀ dist_nonneg hr.le).mpr hzy
  have hn : ‖y-x‖ = r := by rw [← dist_eq_norm,dist_comm,hr']
  rw [dist_eq_norm,show z-y = δ • u - (y-x) by unfold z;abel,
    norm_sub_sq_real,hn,real_inner_smul_left,norm_smul,hu,Real.norm_eq_abs,abs_of_pos hδ] at hs
  apply lt_of_mul_lt_mul_left _ hδ.le
  linarith

#print axioms ContactPatch.balance
#print axioms Angular.SimpleContact.uniform_gap
#print axioms ContactPatch.progress
end Sharpness.Packing
