import LpoOptimal

/-! A guard against dropping continuity. Arbitrary representative values destroy the optimum. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

/-- Without a regularity condition linking the value at zero to nearby values,
the other pointwise signs and the integral do not bound the ratio below. -/
theorem arbitrary_ratio (hd : 0 < d) (hr : 0 < r) (q : ℝ) :
    ∃ g : Space d → ℂ, Integrable g ∧ (∀ x, (g x).im = 0) ∧
      (∀ x, r ≤ ‖x‖ → (g x).re ≤ 0) ∧ (∀ w, (𝓕 g w).im = 0) ∧
      (∀ w, 0 ≤ (𝓕 g w).re) ∧ 0 < (𝓕 g 0).re ∧ (g 0).re / (𝓕 g 0).re = q := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨f,h,_⟩ := attained hd hr
  let g : Space d → ℂ := fun x => if x = 0 then ↑(q * (𝓕 f 0).re) else f x
  have hae : g =ᵐ[volume] f := by
    have hn : ∀ᵐ x : Space d, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with x hx
    simp [g,hx]
  have he : 𝓕 g = 𝓕 f := by
    funext w
    rw [phase_transform,phase_transform]
    exact integral_congr_ae (hae.mono (fun x hx => congrArg (phase x w * ·) hx))
  refine ⟨g,h.int.congr hae.symm,?_,?_,?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [g,hx]
    simpa [g,hx] using h.real x
  · intro x hx
    have hn : x ≠ 0 := by intro h0;rw [h0,norm_zero] at hx; exact hr.not_ge hx
    simpa [g,hn] using h.tail x hx
  rw [he]
  refine ⟨h.spectrum,h.nonneg,h.pos,?_⟩
  simp [g,h.pos.ne']

#print axioms arbitrary_ratio

end Sharpness.Packing.Extension
