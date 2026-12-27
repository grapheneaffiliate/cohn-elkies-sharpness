import GeoWalk

/-! Each deep vertex reaches an entire metric neighborhood in a uniform number of steps. -/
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

theorem hub (hr : 0 < r) (hc : ContactGeometry r f δ) (B : ℝ) :
    ∃ (n : ℕ) (M : ℝ), 0 < M ∧
      ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
      ∀ x ∈ s, x ∈ ball (0 : Space d) (R-M) →
      ∃ z, Walk r s x n z ∧ ∀ y ∈ s, dist z y ≤ B → Walk r s x n y := by
  classical
  obtain ⟨g,L,hg,hL,he⟩ := expansion hr hc B
  obtain ⟨n,hn⟩ := growth_limit d g hg
  refine ⟨n,L+n*r,by positivity,?_⟩
  intro R a s p x hx hi
  rw [mem_ball] at hi
  by_contra! hno
  have hstep (k : ℕ) (hk : k < n) :
      g * (steps r s x k).card ≤ ((steps r s x (k+1)).card : ℝ) := by
    refine he R a s p _ _ (steps_sub (Nat.le_succ k))
      (fun _ hy => (mem_steps.mp hy).endpoints.2) ?_ ?_ ?_
    · intro y hy
      have h₁ := ((mem_steps.mp (steps_sub hk.le hy)).near hr)
      rw [mem_ball]
      linarith only [h₁,dist_triangle y x 0,hi]
    · intro z hz y hy hzy
      exact mem_steps.mpr ((mem_steps.mp hz).step hy (Or.inr hzy))
    · intro z hz
      obtain ⟨y,hy,hb,hn'⟩ := hno z (mem_steps.mp (steps_sub hk.le hz))
      exact ⟨y,hy,fun h => hn' (mem_steps.mp (steps_sub hk h)),hb⟩
  have hg' := (zero_lt_one.trans hg).le
  have hgrowth (k : ℕ) (hk : k ≤ n) : g^k ≤ ((steps r s x k).card : ℝ) := by
    induction k with
    | zero =>
      have hx' : x ∈ steps r s x 0 := mem_steps.mpr (.start hx)
      have hp : 1 ≤ (steps r s x 0).card := Finset.card_pos.mpr ⟨x,hx'⟩
      rw [pow_zero]
      exact_mod_cast hp
    | succ k ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hg').trans (hstep k hk)
  exact hn.not_ge ((hgrowth n le_rfl).trans (steps_growth hr p.sep x n))

#print axioms hub
end Boundary
end Sharpness.Packing
