import FitDistortion

/-! A single bad pair makes a contribution on a set of uniformly positive volume. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

theorem positive_abs {F E : Space d → ℝ} (hR : 64*P.r ≤ Y.R)
    (hx : x ∈ coreSet Y) (ha : 0 < a) (hb : 0 < b)
    (hF : Harmonic P.r Y.s F Y.p (6*Y.R)) (hm : ∀ y ∈ nearSet Y, |F y| ≤ 2)
    (hx' : a ≤ |F x|) (hc : dist c Y.p ≤ Y.R/16)
    (hi : IntegrableOn E (smallBall d)) (hn : ∀ z, 0 ≤ E z)
    (he : ∀ y ∈ nearSet Y, a/2 ≤ |F y| → ∀ z ∈ ball (scale Y c y) (ρ Y), b ≤ E z) :
    share P d a * b ≤ ∫ z in smallBall d, E z := by
  rcases le_total 0 (F x) with h|h
  · rw [abs_of_nonneg h] at hx'
    exact positive hR hx ha hb hF (fun y hy => (le_abs_self _).trans (hm y hy))
      hx' hc hi hn (fun y hy h' => he y hy (h'.trans (le_abs_self _)))
  · rw [abs_of_nonpos h] at hx'
    have h₁ : Harmonic P.r Y.s (fun y => - F y) Y.p (6*Y.R) := by
      intro y hy
      have h₂ := hF y hy
      unfold HarmonicAt at h₂ ⊢
      have he (z : Space d) : -F y - -F z = -(F y-F z) := by ring
      simp only [he,sum_neg_distrib,h₂,neg_zero]
    exact positive hR hx ha hb h₁ (fun y hy => (neg_le_abs _).trans (hm y hy))
      hx' hc hi hn (fun y hy h' => he y hy (h'.trans (neg_le_abs _)))

theorem bound_distortion (e : Exact Y t) (hr : 4 ≤ Y.R)
    (hx : x ∈ nearSet Y) (hy : y ∈ nearSet Y) : |distortion Y t x y| ≤ 2 := by
  have h := compare_lin e hx hy
  linarith only [h,bound_lin hx hy,(div_le_one Y.pos).mpr hr]

theorem pair_lower (e : Exact Y t) (hR : 64*P.r ≤ Y.R) (hr : 4 ≤ Y.R)
    (hx : x ∈ coreSet Y) (hy : y ∈ coreSet Y) (ha : 0 < a)
    (hρ : 2*ρ Y + 4/Y.R ≤ a/8)
    (hb : a ≤ |distortion Y t x y|) :
    share P d a * (share P d (a/2) * (a/8)) ≤ ∫ z in smallBall d, avg Y z := by
  have h₁ := share_pos P d (half_pos ha)
  refine positive_abs hR hx ha (by positivity) (e.harmonic y)
    (fun _ hh => bound_distortion e hr (near_core Y hy) hh)
    (by rw [symm];exact hb) (c:=Y.p) (by rw [dist_self];have := Y.pos;positivity)
    (avg_int Y) (avg_nn Y) ?_
  intro x' hx' hxy z hz
  rw [symm] at hxy
  refine positive_abs hR hy (half_pos ha) (by positivity) (e.harmonic x')
    (fun _ hh => bound_distortion e hr hx' hh)
    hxy (in_window.mp hx').2.le (drift_slice Y z) (fun _ => abs_nonneg _) ?_
  intro y' hy' hxy' v hv
  linarith only [hxy',compare_lin e hx' hy',cell_drift hx' hy' hz hv,hρ]

#print axioms pair_lower
end RigidPair
end Sharpness.Packing.Rigid
