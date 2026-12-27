import RgdLawScale

/-! Compactly supported continuous test sums detect mutual local matching of centers. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


/-- Integration against the counting measure, written as a sum over the ambient space. -/
def observe (S : Set (Space d)) (φ : Space d → ℝ) : ℝ := ∑' x, S.indicator φ x

theorem observation_summable (hr : 0 < r) (hs : Separated r S)
    {φ : Space d → ℝ} (hφ : HasCompactSupport φ) : Summable (S.indicator φ) := by
  apply summable_of_hasFiniteSupport
  have h := separated_locally_finite hr hs hφ.isCompact.isBounded
  apply h.subset
  intro x hx
  change S.indicator φ x ≠ 0 at hx
  by_cases hxs : x ∈ S
  · rw [Set.indicator_of_mem hxs] at hx
    exact ⟨hxs,subset_closure (show x ∈ Function.support φ from hx)⟩
  exact (hx (Set.indicator_of_notMem hxs _)).elim

/-- A probe of height e, supported in the closed ball with that radius. -/
def cone (z : Space d) (e : ℝ) : Space d → ℝ := fun x => max (e-dist x z) 0

theorem cone_continuous (z : Space d) (e : ℝ) : Continuous (cone z e) :=
  (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const

theorem cone_compact (z : Space d) (e : ℝ) : HasCompactSupport (cone z e) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z e) ?_
  intro x hx
  rw [mem_closedBall]
  by_contra! he
  exact hx (max_eq_right (sub_nonpos.mpr he.le))

theorem cone_detect (hr : 0 < r) (hs : Separated r S) (hx : x ∈ S) (hz : dist x z < ε/4) :
    ε/4 < observe S (cone z (ε/2)) := by
  have ht := (observation_summable hr hs (cone_compact z (ε/2))).le_tsum x
    (fun i _ => Set.indicator_nonneg (fun _ _ => le_max_right _ _) i)
  rw [Set.indicator_of_mem hx] at ht
  exact (lt_max_of_lt_left (by linarith)).trans_le ht

theorem cone_hit {e : ℝ} (h : 0 < observe S (cone z e)) :
    ∃ y ∈ S, dist y z < e := by
  by_contra! hn
  have he : S.indicator (cone z e) = 0 := by
    ext y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      exact max_eq_right (sub_nonpos.mpr (hn y hy))
    exact Set.indicator_of_notMem hy _
  simp [observe,he] at h

theorem near_implies_hits (hr : 0 < r) (hs : Separated r S) (Z : Set (Space d))
    (hZ : ball 0 R ⊆ ⋃ z ∈ Z, ball z (ε/4))
    (ht : ∀ z ∈ Z, observe S (cone z (ε/2)) - observe X (cone z (ε/2)) < ε/4) :
    Hits R ε S X := by
  intro x hx hR
  obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (hZ (by simpa using hR : x ∈ ball (0 : Space d) R))
  have hxz' : dist x z < ε/4 := hxz
  have h := cone_detect hr hs hx hxz'
  obtain ⟨y,hy,hzy⟩ := cone_hit (show 0 < observe X (cone z (ε/2)) by linarith [ht z hz])
  refine ⟨y,hy,?_⟩
  linarith [dist_triangle_right x y z,dist_nonneg (x := x) (y := z)]


#print axioms observation_summable
#print axioms cone_continuous
#print axioms cone_compact
#print axioms cone_detect
#print axioms cone_hit
#print axioms near_implies_hits
end Sharpness.Packing.Rigidity
