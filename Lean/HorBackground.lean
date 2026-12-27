import HorGrowing
import HorParseval

/-! Padded background estimate on each given family of growing patches. -/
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

variable {φ : 𝓢(Space d,ℂ)}
open scoped ComplexConjugate

open HalfMass
variable {g : 𝓢(Space d,ℂ)} {G : Growing d r f}

theorem pad_algebra {η N V A E I W : ℝ}
    (hp : 0 < η) (hu : η ≤ 1/4) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hA : A < 1+η) (hv : (1-η)*V < N)
    (he : 0 ≤ N*A-E) (hi : N ≤ I) (hw : W ≤ V*(1+η)) :
    E - 2*1*I + 1^2 * W < 5*η*N := by
  have hx : 1+η ≤ (1+4*η)*(1-η) := by
    linarith only [mul_nonneg hp.le (show 0 ≤ 2-4*η by linarith)]
  have hy := mul_lt_mul_of_pos_left hv (show 0 < 1+4*η by positivity)
  linarith only [he,hi,hw,mul_le_mul_of_nonneg_left hA.le hN,
    mul_le_mul_of_nonneg_left hx hV,hy]

theorem Growing.background (G : Growing d r f) (hd : 0 < d)
    (hp : 0 < ε) (hu : ε ≤ 1/4) (hg : Feasible g r)
    (hn : (𝓕 g 0).re = 1) (hc : (g 0).re < 1+ε) :
    ∀ᶠ n in atTop, (∫ w, spectralIntegrand g (G.s n) (ball 0 (G.padded n)) 1 w) <
      5*ε*(G.s n).card := by
  filter_upwards [G.full _ hp,G.pad_large.eventually (bulk d hd r hg ε hp)] with n hv hw
  have hb : ∀ x ∈ G.s n, x ∈ ball 0 (G.R n+1) :=
    fun x hx => mem_ball.mpr ((mem_closedBall.mp
      ((G.patch n).choose_spec.enclosed x hx)).trans_lt (lt_add_one _))
  have hi := cross_window hg _ _ hb
  rw [hn,mul_one] at hi
  rw [hn] at hw
  unfold spectralIntegrand
  rw [← spectral_energy d r hg (G.s n) _ measurableSet_ball measure_ball_lt_top.ne 1]
  exact pad_algebra hp hu ENNReal.toReal_nonneg (Nat.cast_nonneg _) hc hv
    (off_diagonal hg (G.sep n)) hi hw

theorem mask_le (hc : HasCompactSupport φ) (hg : Feasible g r)
    (h : ∀ w, ‖φ w‖^2 ≤ a*(𝓕 g w).re) (s : Finset (Space d)) (R : ℝ) :
    (∫ w, ‖mask hc s R w‖^2) ≤ a * ∫ w, spectralIntegrand g s (ball 0 R) 1 w := by
  rw [← integral_const_mul]
  refine integral_mono (int_sq _) ((spectral_integrable d r hg _ _
    measurableSet_ball measure_ball_lt_top.ne 1).const_mul _) (fun w => ?_)
  simp only [mask_eval,norm_mul,mul_pow,spectralIntegrand,Complex.ofReal_one,one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h w) (sq_nonneg _)

#print axioms Growing.background
#print axioms mask_le
end Sharpness.Packing.Horizon
