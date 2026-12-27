import ExpPoint

/-! The eventual sign makes every large real shell zero a double zero of the entire profile. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {α β p q : ℝ}
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


variable {F : ℂ → ℂ}

theorem signed_zero (h : Side f g) (hf : IsProfile f F)
    (hd : Differentiable ℂ F) (he : ‖e‖ = 1)
    (hp : OneSign f r) (ht : r^2 < t) (hz : ShellZero f t) :
    F t = 0 ∧ deriv F t = 0 := by
  obtain ⟨x,hx,h₀⟩ := hz
  have hv : F t = 0 := by rw [← hx,hf x,h₀]
  have hh : ∀ᶠ u : ℝ in 𝓝 t, ∃ y : Space d, r ≤ ‖y‖ ∧ F u = f y := by
    filter_upwards [lt_mem_nhds ht] with u hu
    have hl := (sq_nonneg r).trans hu.le
    have hq : ‖Real.sqrt u • e‖^2 = u := by
      rw [norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hl]
    exact ⟨_,by nlinarith [norm_nonneg (Real.sqrt u • e)],
      (congrArg (fun z : ℝ => F z) hq.symm).trans (hf _)⟩
  have hc := (hd (t:ℂ)).hasDerivAt.comp_ofReal
  have hi : (deriv F t).im = 0 := by
    have hm : IsLocalMax (fun u : ℝ => (F u).im) t := by
      filter_upwards [hh] with u hu
      obtain ⟨y,_,hy⟩ := hu
      change (F u).im ≤ (F t).im
      rw [hy,h.real,hv,Complex.zero_im]
    exact hm.hasDerivAt_eq_zero (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc)
  refine ⟨hv,Complex.ext ?_ hi⟩
  rcases hp with hp|hp
  · refine IsLocalMax.hasDerivAt_eq_zero ?_ (d_re hc)
    filter_upwards [hh] with u hu
    obtain ⟨y,hr,hy⟩ := hu
    change (F u).re ≤ (F t).re
    rw [hy,hv,Complex.zero_re]
    exact hp y hr
  refine IsLocalMin.hasDerivAt_eq_zero ?_ (d_re hc)
  filter_upwards [hh] with u hu
  obtain ⟨y,_,hy⟩ := hu
  change (F t).re ≤ (F u).re
  rw [hy,hv,Complex.zero_re]
  exact hp y

theorem double_mesh (h : Side f g) (hf : IsProfile f F)
    (hd : Differentiable ℂ F) (he : ‖e‖ = 1)
    (hp : Pattern (ShellZero f) a b) :
    ∃ ρ, Mesh ρ a ∧ ∀ i, F (ρ i) = 0 ∧ deriv F (ρ i) = 0 := by
  obtain ⟨r,_,hr⟩ := h.sign
  obtain ⟨u,hu,hz⟩ := hp.fine
  obtain ⟨N,hN⟩ := hu.unbounded (r^2+1)
  have hh (i : ℕ) : r^2 < u (N+i) :=
    (lt_add_one _).trans_le (hN.trans (hu.strict.monotone (Nat.le_add_right _ _)))
  refine ⟨fun i => u (N+i),⟨(sq_nonneg r).trans_lt (hh 0),
    fun _ _ hi => hu.strict (Nat.add_lt_add_left hi N),?_,?_⟩,
    fun i => signed_zero h hf hd he hr (hh i) (hz _)⟩
  · intro x
    obtain ⟨i,hi⟩ := hu.unbounded x
    exact ⟨i,hi.trans (hu.strict.monotone (Nat.le_add_left _ _))⟩
  intro i
  rw [← Nat.add_assoc]
  exact hu.gap _


#print axioms signed_zero
#print axioms double_mesh
end Sharpness.Packing.Window
