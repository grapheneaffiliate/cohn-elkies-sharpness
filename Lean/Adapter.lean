import Signatures
import Sharpness.ProofBoundary

/-!
A version-local adapter. All hypotheses are theorem arguments. In particular
this module does not import a binary produced by a different Lean compiler.
-/
set_option autoImplicit false
open scoped SchwartzMap FourierTransform
namespace Sharpness.Packing.MagicBridge
open HalfMass

variable {d : ℕ}

/-- Use an exact normalized auxiliary function at its natural cutoff. -/
theorem exact_of_magic (f : 𝓢(Space d, ℂ)) (P : ℝ → ℂ)
    (profile : ∀ x : Space d, f x = P (‖x‖ ^ 2))
    (re_f : ∀ x, ((f x).re : ℂ) = f x)
    (re_hat : ∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x)
    (zero : f 0 = 1) (hat_zero : 𝓕 f 0 = 1)
    (tail : ∀ x, ‖x‖ ≥ radius d → (f x).re ≤ 0)
    (hat : ∀ x, (𝓕 f x).re ≥ 0) :
    Feasible f (radius d) ∧ cost f = 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, hat, tail⟩, ?_⟩
  · intro x y hxy
    change ‖x‖ = ‖y‖ at hxy
    rw [profile x, profile y, hxy]
  · intro x
    exact (congrArg Complex.im (re_f x)).symm
  · intro x
    exact (congrArg Complex.im (re_hat x)).symm
  · simp [hat_zero]
  · simp [cost, zero, hat_zero]

theorem approaching_of_exact {f : 𝓢(Space d, ℂ)}
    (h : Feasible f (radius d) ∧ cost f = 1) : ApproachingTests d := by
  intro ε hε
  exact ⟨f, h.1, h.2.trans_lt (lt_add_of_pos_right _ hε)⟩

theorem both (h₈ : ApproachingTests 8) (h₂₄ : ApproachingTests 24)
    (hd : d = 8 ∨ d = 24) : ApproachingTests d := by
  rcases hd with rfl | rfl
  · exact h₈
  · exact h₂₄

theorem sharp_of_both (h₈ : ApproachingTests 8) (h₂₄ : ApproachingTests 24)
    (hd : d = 8 ∨ d = 24) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) :=
  equality_scale d _ r (radius_pos d) hr (examples_of_tests hd (both h₈ h₂₄ hd))

theorem exact_of_raw (h : RawTest d (radius d)) :
    ∃ f : 𝓢(Space d, ℂ), Feasible f (radius d) ∧ cost f = 1 := by
  obtain ⟨f, P, hP, hre, hre', hz, hz', ht, hn⟩ := h
  exact ⟨f, exact_of_magic f P hP hre hre' hz hz' ht hn⟩

theorem approaching_of_raw (h : RawTest d (radius d)) : ApproachingTests d := by
  obtain ⟨_, hf⟩ := exact_of_raw h
  exact approaching_of_exact hf

theorem tests_of_raw (h₈ : RawTest 8 (Real.sqrt 2)) (h₂₄ : RawTest 24 2)
    (hd : d = 8 ∨ d = 24) : ApproachingTests d :=
  both (approaching_of_raw (by rw [radius_eight]; exact h₈))
    (approaching_of_raw (by rw [radius_twenty_four]; exact h₂₄)) hd

theorem sharp_of_raw (h₈ : RawTest 8 (Real.sqrt 2)) (h₂₄ : RawTest 24 2)
    (hd : d = 8 ∨ d = 24) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) :=
  equality_scale d _ r (radius_pos d) hr (examples_of_tests hd (tests_of_raw h₈ h₂₄ hd))

#print axioms exact_of_raw
#print axioms approaching_of_raw
#print axioms tests_of_raw
#print axioms sharp_of_raw
#print axioms exact_of_magic
#print axioms approaching_of_exact
#print axioms both
#print axioms sharp_of_both
end Sharpness.Packing.MagicBridge
