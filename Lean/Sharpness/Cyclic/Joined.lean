import Sharpness.Cyclic.Support
import Sharpness.Cyclic.Weights
import Sharpness.Cyclic.LiftOrder

set_option autoImplicit false
namespace Sharpness.Cyclic

variable {n M : ℕ} [NeZero n]

def GapResult (w : ZMod n → ℝ) (M : ℕ) : Prop :=
  (∀ a, ∃ i ∈ Finset.Icc 1 M, w (a + (i : ZMod n)) ≠ 0) ∧
  (∀ a, (∀ i : ℕ, 0 < i → i < M → w (a + (i : ZMod n)) = 0) →
    ∃ c : ℝ, 0 < c ∧ ∀ x, w x = if M ∣ (x-a).val then c else 0)

/-- Every unit coordinate gives the gap bound and its equality case. -/
theorem cyclic {w : ZMod n → ℝ}
    (hM : 0 < M) (hMn : M ∣ n) (hw : ∀ x, 0 ≤ w x) (hne : ∃ x, w x ≠ 0)
    (hs : ∀ j, ZMod.dft (fun x => (w x : ℂ)) j ≠ 0 → addOrderOf j ≤ M) :
    ∀ u : (ZMod n)ˣ, GapResult (fun x : ZMod n => w (↑u * x)) M := by
  intro u
  have ho := unit_support_order w u (M := M) (by
    intro j
    rw [dft_eq_mathlib]
    exact hs j)
  have hw' : ∀ x : ZMod n, 0 ≤ w (↑u * x) := fun _ => hw _
  have hn' : ∃ x : ZMod n, w (↑u * x) ≠ 0 := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx⟩ := u.mulLeft.surjective y
    exact ⟨x, by change ↑u * x = y at hx; rw [hx]; exact hy⟩
  refine ⟨exists_support_in_window hM hMn hw' hn' ho, ?_⟩
  intro a ha
  have hc := support_subset_coset hM hMn hw' hn' ho a ha
  apply constant_on_coset ZMod.stdAddChar ZMod.injective_stdAddChar hM hMn hw' hn' hc
  intro k
  simpa only [dft_eq_mathlib, ZMod.dft_apply, smul_eq_mul] using ho k

#print axioms cyclic
end Sharpness.Cyclic
