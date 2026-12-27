import VolCompare

/-! The physical volume of the disjoint balls and their relation to counts of centers. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def covered (r : ℝ) (S : Set (Space d)) : Set (Space d) := ⋃ x ∈ S, ball x (r/2)
def occupied (r : ℝ) (S : Set (Space d)) (R : ℝ) : ℝ≥0∞ :=
  volume (covered r S ∩ ball 0 R)
def oneBall (d : ℕ) (r : ℝ) := volume (ball (0 : Space d) (r/2))
def whole (r : ℝ) (S : Set (Space d)) (R : ℝ) : ℝ≥0∞ :=
  oneBall d r * (↑(S ∩ ball 0 R).encard : ℝ≥0∞)

theorem finite_volume (hs : Separated r S) (he : (s : Set (Space d)) = S ∩ ball 0 R) :
    volume (⋃ x ∈ s, ball x (r/2)) = whole r S R := by
  have hdis : (s : Set (Space d)).PairwiseDisjoint (fun x => ball x (r/2)) := by
    intro x hx y hy hne
    apply ball_disjoint_ball
    rw [add_halves]
    exact hs (he.subset hx).1 (he.subset hy).1 hne
  unfold whole oneBall
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball),
    ← he,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe]
  refine Eq.trans (sum_congr rfl fun x _ => Measure.addHaar_ball_center volume x (r/2)) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem inner_count (hr : 0 < r) (hs : Separated r S) (R : ℝ) :
    whole r S R ≤ occupied r S (R+r/2) := by
  obtain ⟨s,he,_⟩ := count_finite hr hs R
  rw [← finite_volume hs he]
  apply measure_mono
  intro y hy
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨hx1,hx2⟩ := he.subset hx
  refine ⟨Set.mem_iUnion₂.mpr ⟨x,hx1,h⟩,mem_ball.mpr ?_⟩
  rw [mem_ball] at h hx2
  linarith [dist_triangle y x 0]

theorem outer_count (hr : 0 < r) (hs : Separated r S) (R : ℝ) :
    occupied r S R ≤ whole r S (R+r/2) := by
  obtain ⟨s,he,_⟩ := count_finite hr hs (R+r/2)
  rw [← finite_volume hs he]
  apply measure_mono
  rintro y ⟨hy,hR⟩
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp hy
  refine Set.mem_iUnion₂.mpr ⟨x,he.symm.subset ⟨hx,mem_ball.mpr ?_⟩,h⟩
  rw [mem_ball] at h hR
  linarith [dist_triangle x y 0,dist_comm y x]

/-- Limsup of the fraction covered by balls of radius r/2 in the given set of centers. -/
def fraction (r : ℝ) (S : Set (Space d)) : ℝ≥0∞ := value d (occupied r S)

theorem fraction_eq (hr : 0 < r) (hs : Separated r S) : fraction r S = oneBall d r * upper S := by
  have he : fraction r S = value d (whole r S) :=
    (comparison d (half_pos hr) fun R _ => outer_count hr hs R).antisymm
      (comparison d (half_pos hr) fun R _ => inner_count hr hs R)
  have ht : oneBall d r ≠ ∞ := measure_ball_lt_top.ne
  rw [he,upper,← ENNReal.limsup_const_mul_of_ne_top ht]
  apply limsup_congr
  filter_upwards with T
  unfold ratio whole
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc]

/-- Optimal packing fraction at positive separation r. -/
def optimum (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ S : Set (Space d), ⨆ _ : Separated r S, fraction r S

theorem optimum_eq (d : ℕ) (hr : 0 < r) : optimum d r = oneBall d r * density d r := by
  unfold optimum density
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun S => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun hs => fraction_eq hr hs

theorem ball_cancel (d : ℕ) (hr : 0 < r) (a b : ℝ≥0∞) :
    oneBall d r * a = oneBall d r * b ↔ a = b :=
  ENNReal.mul_right_inj (measure_ball_pos volume (0 : Space d) (half_pos hr)).ne'
    measure_ball_lt_top.ne


#print axioms finite_volume
#print axioms inner_count
#print axioms outer_count
#print axioms fraction_eq
#print axioms optimum_eq
#print axioms ball_cancel
end Sharpness.Packing.Volume
