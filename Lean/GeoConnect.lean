import GeoHub
import GeoDescent

/-! A uniform local contact path, derived directly in finite patches. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

open Boundary
variable {δ : ℝ}

def LocalPaths (r : ℝ) (f : Space d → ℂ) :=
  ∀ D : ℝ, 0 < D → ∃ (N : ℕ) (L : ℝ), 0 < L ∧
    ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
    ∀ x ∈ s, x ∈ ball (0 : Space d) (R-L) →
    ∀ y ∈ s, dist x y ≤ D → Walk r s x N y

theorem ContactGeometry.local_paths (hc : ContactGeometry r f δ) (hr : 0 < r) :
    LocalPaths r f := by
  intro D hD
  obtain ⟨n,M,hM,hh⟩ := hub hr hc (reach r δ)
  obtain ⟨m,hm⟩ := exists_nat_gt ((D+n*r)^2)
  have hδ := hc.positive
  let L : ℝ := M+D+r+δ+m*r
  have hL : 0 < L := by unfold L;positivity
  refine ⟨n+m,L,hL,?_⟩
  intro R a s p x hx hi y hy hxy
  have h₁ : x ∈ ball (0 : Space d) (R-M) := by
    refine ball_subset_ball ?_ hi
    unfold L
    linarith only [hr,hD,hδ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hr.le]
  obtain ⟨z,hz,hall⟩ := hh R a s p x hx h₁
  have hy' : y ∈ ball (0 : Space d) (R-r-δ-m*r) := by
    rw [mem_ball] at hi ⊢
    unfold L at hi
    linarith only [hM,hxy,hi,dist_triangle y x 0,dist_comm y x]
  have hdist : dist y z ≤ D+n*r := by
    linarith only [hxy,dist_triangle y x z,hz.near hr,dist_comm y x,dist_comm x z]
  have hl := (pow_le_pow_left₀ dist_nonneg hdist 2).trans hm.le
  obtain ⟨w,hw,hw'⟩ := Boundary.descend hr hc p z m hy hy' hl
  exact (hall w hw.endpoints.2 hw').join hw.flip

theorem equality_local_paths (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ (S : Set (Space d)) (f : Space d → ℂ) (δ : ℝ),
      EqualityData (unitRadius d) S f ∧ QuietWindows (unitRadius d) S f ∧
      ContactGeometry (unitRadius d) f δ ∧ LocalPaths (unitRadius d) f := by
  obtain ⟨h5,S,f,δ,hd',hq,hc⟩ := (sharp_contact_geometry hd hr).mp he
  exact ⟨h5,S,f,δ,hd',hq,hc,hc.local_paths (unitRadius_pos d)⟩

#print axioms ContactGeometry.local_paths
#print axioms equality_local_paths
end Sharpness.Packing
