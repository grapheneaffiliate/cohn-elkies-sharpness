import StbLimit
import RgdModels

/-! Each center without a matching model costs a disjoint ball of exceptional origins. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

/-- A match tracks every point on both sides of the open window.
The partner is allowed to lie just outside the window. -/
def Fits (r T ε : ℝ) (S : Set (Space d)) : Prop :=
  (d = 8 ∨ d = 24) ∧ ∃ Y : Set (Space d), Shape r Y ∧ Close T ε Y S

def exceptional (r T ε : ℝ) (d : ℕ) : Set (Config d r) :=
  (interior {U : Config d r | Fits r (T+ε) (ε/2) U.pts})ᶜ

theorem exceptional_closed (d : ℕ) (r T ε : ℝ) :
    IsClosed (exceptional r T ε d) := isOpen_interior.isClosed_compl

theorem exact_avoids (hr : 0 < r) (h : d = 8 ∨ d = 24) (T : ℝ) (he : 0 < ε)
    {U : Config d r} (hu : Shape r U.pts) : U ∉ exceptional r T ε d := by
  have hv : U ∈ interior {V : Config d r | Fits r (T+ε) (ε/2) V.pts} :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (close_nhds hr U (T+ε) (half_pos he)) (fun _ hV => ⟨h,U.pts,hu,hV⟩))
  exact fun hn => hn hv

theorem viewed_close (S : Set (Space d)) (T : ℝ) (h : dist x y < ε) :
    Close T ε (viewed x S) (viewed y S) := by
  have hn : dist (-x) (-y) < ε := by rwa [dist_neg_neg]
  simpa only [orbit,neg_neg] using
    (show Close T ε (orbit S (-x)) (orbit S (-y)) from
      ⟨orbit_hits _ _ hn,orbit_hits _ _ (by rwa [dist_comm])⟩)

theorem nearby_exceptional (U : Config d r) (he : 0 < ε)
    (hn : ¬ Fits r T ε (viewed x U.pts)) (hd : dist y x < ε/2) :
    shift y U ∈ exceptional r T ε d := by
  intro h
  obtain ⟨h₁,Y,hY,hc⟩ := interior_subset h
  exact hn ⟨h₁,Y,hY,compose_close he hc (viewed_close U.pts (T+ε) hd)⟩

theorem disjoint_volume {a : ℝ} (ha : a+a ≤ r)
    (hs : Separated r (t : Set (Space d))) :
    volume (⋃ x ∈ t, ball x a) = (t.card:ℝ≥0∞) * volume (ball (0 : Space d) a) := by
  have hdis : (t : Set (Space d)).PairwiseDisjoint (fun x => ball x a) := by
    intro x hx y hy hne
    exact ball_disjoint_ball (ha.trans (hs hx hy hne))
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => Measure.addHaar_ball_center volume x a) ?_
  rw [Finset.sum_const,nsmul_eq_mul]

theorem exceptional_lower (U : Config d r) (hR : 0 < R)
    (he : 0 < ε) (ha : a ≤ ε/2) (ha' : a+a ≤ r)
    (ht : (t : Set (Space d)) ⊆ U.pts) (hb : ∀ x ∈ t, ‖x‖+a ≤ R)
    (hn : ∀ x ∈ t, ¬ Fits r T ε (viewed x U.pts)) :
    (t.card:ℝ) / vol d R * vol d a ≤
      (law U hR : Measure (Config d r)).real (exceptional r T ε d) := by
  let E := exceptional r T ε d
  have hsub : (⋃ x ∈ t, ball x a) ⊆ {y | shift y U ∈ E} ∩ ball 0 R := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp hy
    rw [mem_ball] at hxy
    exact ⟨nearby_exceptional U he (hn x hx) (hxy.trans_le ha),
      mem_ball.mpr (by linarith [hb x hx,dist_triangle y x 0,dist_zero_right x])⟩
  have hμ : (volume (ball (0 : Space d) R))⁻¹ * volume (⋃ x ∈ t, ball x a) ≤
      (law U hR : Measure (Config d r)) E := by
    rw [law_eval U hR (exceptional_closed d r T ε).measurableSet]
    exact mul_le_mul_right (measure_mono hsub) _
  have hh := ENNReal.toReal_mono (measure_ne_top _ E) hμ
  rw [disjoint_volume ha' (fun _ hx _ hy hne => U.sep (ht hx) (ht hy) hne),
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_natCast] at hh
  rw [measureReal_def,vol,vol]
  exact le_trans (le_of_eq (by ring)) hh

#print axioms exceptional_closed
#print axioms exact_avoids
#print axioms viewed_close
#print axioms nearby_exceptional
#print axioms disjoint_volume
#print axioms exceptional_lower
end Sharpness.Packing.Stability
