import HorWeight

/-! Uniform absolute sums on separated sets and exact removal of a finite subset. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

def series (X : Set (Space d)) (g : Space d → ℂ) := ∑' x : X, g x

theorem finite_bound (hr : 0 < r) (hs : Separated r X) (t : Finset X) :
    (∑ x ∈ t, wt (x:Space d)) ≤ scaleConst r d * 2 := by
  classical
  rw [← sum_image (f:=wt) (g:=Subtype.val) Subtype.val_injective.injOn]
  refine total_weight hr ?_
  intro x hx y hy hne
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  exact hs x.property y.property hne

theorem summable_wt (hr : 0 < r) (hs : Separated r X) :
    Summable (fun x : X => wt (x:Space d)) :=
  summable_of_sum_le (fun _ => (wt_pos _).le) (finite_bound hr hs)

theorem bound_wt (hr : 0 < r) (hs : Separated r X) :
    (∑' x : X, wt (x:Space d)) ≤ scaleConst r d * 2 :=
  (summable_wt hr hs).tsum_le_of_sum_le (finite_bound hr hs)

theorem sum_decay (hr : 0 < r) (hs : Separated r X) (ha : 0 ≤ a)
    (h : ∀ x ∈ X, ‖f x‖ ≤ a * wt x) :
    Summable (fun x : X => f x) ∧ ‖series X f‖ ≤ a*(scaleConst r d * 2) := by
  have hu := (summable_wt hr hs).mul_left a
  have he : Summable (fun x : X => ‖f x‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => h x x.property)
  have h₁ := he.tsum_le_tsum (fun x : X => h x x.property) hu
  rw [tsum_mul_left] at h₁
  exact ⟨he.of_norm,(norm_tsum_le_tsum_norm he).trans
    (h₁.trans (mul_le_mul_of_nonneg_left (bound_wt hr hs) ha))⟩

theorem series_cut (h : Summable (fun x : X => f x)) (ht : (s:Set _) ⊆ X) :
    (∑ x ∈ s, f x) + series (X \ s) f = series X f := by
  classical
  have hi := (summable_subtype_iff_indicator (s:=X) (f:=f)).mp h
  have hh := hi.sum_add_tsum_compl (s:=s)
  rw [_root_.tsum_subtype] at hh
  have he : (s:Set (Space d))ᶜ.indicator (X.indicator f) = (X \ s).indicator f := by
    funext x
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ X <;> simp [Set.indicator,hx,hy]
  rw [he] at hh
  unfold series
  rw [_root_.tsum_subtype,_root_.tsum_subtype]
  refine Eq.trans ?_ hh
  congr 1
  exact sum_congr rfl (fun _ hx => (Set.indicator_of_mem (ht hx) f).symm)

#print axioms sum_decay
#print axioms series_cut
end Sharpness.Packing.Horizon
