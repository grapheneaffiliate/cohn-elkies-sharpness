import Sharpness.CEFiniteCriterion
import Sharpness.CEProof
import Sharpness.CEVolume
import Sharpness.CEContact
import Sharpness.CEDensityScale

/-! Finite counts and a uniform upper estimate with no changes to the density definition. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def number (S : Set (Space d)) (R : ℝ) : ℝ := (S ∩ ball 0 R).ncard

theorem volume_pos (d : ℕ) (hR : 0 < R) : 0 < vol d R :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) hR).ne' measure_ball_lt_top.ne

theorem nonneg_number (S : Set (Space d)) (R : ℝ) : 0 ≤ number S R := Nat.cast_nonneg _

theorem count_finite (hr : 0 < r) (hs : Separated r S) (R : ℝ) :
    ∃ s : Finset (Space d), (s : Set (Space d)) = S ∩ ball 0 R ∧
      (s.card : ℝ) = number S R := by
  have h := separated_locally_finite hr hs (isBounded_ball (x := 0) (r := R))
  refine ⟨h.toFinset,h.coe_toFinset,?_⟩
  unfold number
  rw [← Set.ncard_coe_finset,h.coe_toFinset]

theorem count_lower (hr : 0 < r) (hs : Separated r S)
    (ht : (s:Set (Space d)) ⊆ S ∩ ball 0 R) : (s.card:ℝ) ≤ number S R := by
  have h := Set.ncard_le_ncard ht (separated_locally_finite hr hs isBounded_ball)
  rw [Set.ncard_coe_finset] at h
  unfold number
  exact_mod_cast h

theorem count_upper (hr : 0 < r) (hs : Separated r S) (h : upper S < ENNReal.ofReal c) :
    ∀ᶠ R : ℝ in atTop, number S R ≤ c * vol d R := by
  have hc : 0 < c := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  filter_upwards [eventually_lt_of_limsup_lt h,eventually_gt_atTop (0:ℝ)] with R hR hp
  obtain ⟨s,he,hn⟩ := count_finite hr hs R
  have hh := (ENNReal.div_le_iff (measure_ball_pos volume (0 : Space d) hp).ne'
    measure_ball_lt_top.ne).mp hR.le
  have hx := (ENat.toENNReal_mono (Set.encard_le_encard he.subset)).trans hh
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,hn] at hx
  have hv := volume_pos d hp
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ c * vol d R),
    ENNReal.ofReal_mul hc.le]
  unfold vol
  rwa [ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem uniform (hd : 0 < d) (hr : 0 < r) (hc : LP d r < c) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Set (Space d), Separated r S → number S R ≤ c * vol d R := by
  filter_upwards [finite_window_bound hd hr hc] with R h
  intro S hs
  obtain ⟨s,he,hn⟩ := count_finite hr hs R
  rw [← hn]
  exact h s (fun _ hx _ hy hxy => hs (he.subset hx).1 (he.subset hy).1 hxy)
    (fun _ hx => (he.subset hx).2)


#print axioms volume_pos
#print axioms nonneg_number
#print axioms count_finite
#print axioms count_lower
#print axioms count_upper
#print axioms uniform
end Sharpness.Packing.Rigidity
