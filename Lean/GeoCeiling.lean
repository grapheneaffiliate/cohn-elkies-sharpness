import GeoDense
import Sharpness.CEPairs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Transfer a ball estimate to the volume of any measurable envelope. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Strain
variable {L T δ : ℝ} {c y z : Space d}

variable {b W : ℝ}

def WindowCap (d : ℕ) (r W b : ℝ) : Prop :=
  ∀ z : Space d, ∀ t : Finset (Space d), Separated r (t : Set (Space d)) →
    (∀ x ∈ t, x ∈ ball z W) → (t.card : ℝ) ≤ b * vol d W

theorem cap_exists (hd : 0 < d) (hr : 0 < r) (hb : LP d r < b) :
    ∃ W > 0, WindowCap d r W b := by
  classical
  obtain ⟨W,hW,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (finite_window_bound hd hr hb)).exists
  refine ⟨W,hW,fun z t hs ht => ?_⟩
  let g (x : Space d) := x-z
  have hi : Function.Injective g := fun _ _ e => sub_left_inj.mp e
  rw [← card_image_of_injective t hi]
  apply h
  · intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [show dist (g u) (g v) = dist u v by exact dist_sub_right u v z]
    exact hs hu hv (fun e => hxy (congrArg g e))
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [mem_ball,dist_zero_right]
    exact (dist_eq_norm u z) ▸ (mem_ball.mp (ht _ hu))

theorem envelope (hW : 0 < W) (hcap : WindowCap d r W b)
    (hs : Separated r (s : Set (Space d))) {B : Set (Space d)}
    (hM : MeasurableSet B) (hB : volume B ≠ ⊤) (hcov : ∀ x ∈ s, ball x W ⊆ B) :
    (s.card : ℝ) ≤ b * volume.real B := by
  classical
  let g (x : Space d) := (ball x W).indicator (fun _ => (1:ℝ))
  have hi (x : Space d) (_ : x ∈ s) : IntegrableOn (g x) B volume :=
    (integrableOn_const hB).indicator measurableSet_ball
  have he (x : Space d) (hx : x ∈ s) : (∫ z in B, g x z) = vol d W := by
    unfold g
    rw [setIntegral_indicator measurableSet_ball, Set.inter_eq_right.mpr (hcov x hx),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.addHaar_ball_center]
    rfl
  have hu (z : Space d) : ∑ x ∈ s, g x z ≤ b * vol d W := by
    let t := s.filter (fun x => z ∈ ball x W)
    have ht : ∀ x ∈ t, x ∈ ball z W := by
      intro x hx
      rw [mem_ball, dist_comm]
      exact (mem_filter.mp hx).2
    have ht' := hcap z t (fun _ hx _ hy => hs (mem_filter.mp hx).1 (mem_filter.mp hy).1) ht
    simpa [g,Set.indicator,← Finset.sum_filter,t] using ht'
  have hsum : IntegrableOn (fun z => ∑ x ∈ s, g x z) B volume :=
    integrable_finsetSum _ hi
  have hle := setIntegral_mono_on hsum (integrableOn_const (C := b * vol d W) hB)
    hM (fun z _ => hu z)
  rw [integral_finsetSum s hi, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
    setIntegral_const, smul_eq_mul] at hle
  have hpos : 0 < vol d W :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hW).ne' measure_ball_lt_top.ne
  exact le_of_mul_le_mul_right (hle.trans_eq (by ring)) hpos

#print axioms cap_exists
#print axioms envelope
end Strain
end Sharpness.Packing
