import Sharpness.Zeros

/-!
# The zero-profile convention in the radial inequality

The divisor of any constant function, including the identically zero
function, vanishes in Mathlib. A strictly positive lower density therefore
forces a nonconstant profile before any estimate on its optimal rate.
-/
set_option autoImplicit false
namespace Sharpness

theorem positiveCount_constant (c : ℂ) (x r : ℝ) :
    positiveCount (fun _ => c) x r = 0 := by
  simp [positiveCount, mass, MeromorphicOn.divisor_const]

theorem no_constant_density (c : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ¬ LowerDensity (fun _ => c) δ := by
  intro h
  obtain ⟨L,hL,hc⟩ := h (δ/2) (half_pos hd) (half_lt_self hd)
  have hbad := hc L L le_rfl le_rfl
  rw [positiveCount_constant] at hbad
  exact hbad.not_gt (by positivity)

theorem LowerDensity.nonconstant {F : ℂ → ℂ} {δ : ℝ} (h : LowerDensity F δ)
    (hd : 0 < δ) (c : ℂ) : ∃ z : ℂ, F z ≠ c := by
  by_contra! hn
  exact no_constant_density c hd (show LowerDensity (fun _ => c) δ by rwa [← funext hn])

theorem zero_threshold_control :
    LowerDensity (fun _ => (0 : ℂ)) 0 ∧ ¬ LowerDensity (fun _ => (0 : ℂ)) 1 :=
  ⟨fun _ ha hb => (ha.not_gt hb).elim, no_constant_density 0 one_pos⟩

#print axioms positiveCount_constant
#print axioms no_constant_density
#print axioms LowerDensity.nonconstant
#print axioms zero_threshold_control
end Sharpness
