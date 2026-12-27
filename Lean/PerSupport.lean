import PerSynthesis

/-! Reciprocal translations of the active set and rigidity of two exact grids. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

def OnStep (a : ℝ) (x : Space d) := ∃ n : ℤ, ‖x‖^2 = a*n

structure ExactSteps (L : Submodule ℤ (Space d)) (s : Finset (Space d))
    (X : Set (Space d)) (a b : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  product : a*b = 4
  space : ∀ x ∈ X, ∀ y ∈ X, OnStep a (x-y)
  freq : ∀ w, Active L s w → OnStep b w

theorem Reps.sub_hull (h : Reps L X s) (h₀ : 0 ∈ X) : L ≤ hullZ X :=
  fun _ hx => in_hull h₀ (period_mem h₀ (h.shift hx))

theorem Reps.amp_period (h : Reps L X s) (h₀ : 0 ∈ X)
    (hp : p ∈ dual (hullZ X)) (w : Space d) : amp s (w+p) = amp s w := by
  exact sum_congr rfl fun y hy => by
    rw [phase_add_left,phase_of_integral (dual_pair hp (in_hull h₀ (h.sub hy))),mul_one]

theorem Reps.active_shift (h : Reps L X s) (h₀ : 0 ∈ X)
    (hp : p ∈ dual (hullZ X)) (hw : Active L s w) : Active L s (w+p) := by
  have he : p ∈ dual L := fun y hy => dual_pair hp (h.sub_hull h₀ hy)
  exact ⟨(dual L).add_mem hw.1 he,by rw [h.amp_period h₀ hp];exact hw.2⟩

theorem Reps.active_sub (h : Reps L X s) (h₀ : 0 ∈ X)
    (hp : p ∈ dual (hullZ X)) : Active L s p := by
  have ht : (s.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr (h.nonempty h₀)).ne'
  have ha : Active L s 0 := ⟨(dual L).zero_mem,by rwa [amp_at_zero]⟩
  simpa only [zero_add] using h.active_shift h₀ hp ha

theorem step_pair (hx : OnStep a x) (hy : OnStep a y) (h : OnStep a (x-y)) :
    ∃ m : ℤ, ⟪x,y⟫ = a/2 * m := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := h
  rw [norm_sub_sq_real] at hk
  refine ⟨i+j-k,?_⟩
  push_cast
  linarith

theorem ExactSteps.integral (he : ExactSteps L s X a b) (h₀ : 0 ∈ X) :
    IntegralAt (hullZ X) (a/2) := by
  have hh (x : Space d) (hx : x ∈ X) : OnStep a x := by
    simpa only [sub_zero] using he.space x hx 0 h₀
  have hu : hullZ X ≤ Submodule.span ℤ X := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (Submodule.span ℤ X).sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hi := integral_on_span (a:=a/2) X (fun x hx y hy => step_pair (hh x hx) (hh y hy)
    (he.space x hx y hy))
  exact fun _ hx _ hy => hi _ (hu hx) _ (hu hy)

theorem ExactSteps.pair (he : ExactSteps L s X a b) (h : Reps L X s) (h₀ : 0 ∈ X)
    (hw : Active L s w) (hp : p ∈ dual (hullZ X)) : ∃ m : ℤ, ⟪w,p⟫ = b/2 * m :=
  step_pair (he.freq _ hw) (he.freq _ (h.active_sub h₀ hp))
    (he.freq _ (by rw [sub_eq_add_neg];exact h.active_shift h₀ ((dual _).neg_mem hp) hw))

theorem ExactSteps.support (he : ExactSteps L s X a b) (h : Reps L X s) (h₀ : 0 ∈ X)
    (hw : Active L s w) : w ∈ dual (hullZ X) := by
  intro x hx
  have ht : b/2 * (a/2) = 1 := by linarith [he.product]
  have hp : (b/2) • x ∈ dual (hullZ X) := by
    intro y hy
    obtain ⟨n,hn⟩ := he.integral h₀ x hx y hy
    exact ⟨n,by rw [real_inner_smul_left,hn,← mul_assoc,ht,one_mul]⟩
  obtain ⟨m,hm⟩ := he.pair h h₀ hw hp
  rw [real_inner_smul_right] at hm
  exact ⟨m,mul_left_cancel₀ (half_pos he.right).ne' hm⟩

#print axioms ExactSteps.support
end Sharpness.Packing.Periodic
