import HorEquivariant

/-! Schwartz regularity of a compactly masked Fourier discrepancy. -/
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

def bg (d : ℕ) (R : ℝ) (w : Space d) := ∫ x in ball (0 : Space d) R, phase w x

def diff (s : Finset (Space d)) (R : ℝ) (w : Space d) :=
  (∑ x ∈ s, phase w x) - bg d R w

theorem bg_smooth (d : ℕ) (R : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (bg d R) := by
  let B := ball (0 : Space d) R
  let g := B.indicator (fun _ => (1:ℂ))
  have he : bg d R = 𝓕 g := by
    funext w
    rw [bg,Real.fourier_eq',← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      change phase w x = phase x w * g x
      rw [phase_swap,show g x = 1 from Set.indicator_of_mem hx _,mul_one]
    rw [Set.indicator_of_notMem hx]
    change 0 = phase x w * g x
    rw [show g x = 0 from Set.indicator_of_notMem hx _,mul_zero]
  rw [he]
  apply Real.contDiff_fourier
  intro n _
  have h : IntegrableOn (fun x : Space d => ‖x‖^n) B :=
    ((continuous_norm.pow n).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Space d) R)).mono_set ball_subset_closedBall
  have he' : (fun x => ‖x‖^n * ‖g x‖) = B.indicator (fun x => ‖x‖^n) := by
    funext x
    by_cases hx : x ∈ B <;> simp [g,Set.indicator,hx]
  rw [he']
  exact h.integrable_indicator measurableSet_ball

theorem diff_smooth (s : Finset (Space d)) (R : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (diff s R) :=
  (ContDiff.sum (s:=s) (f:=fun x w => phase w x) (fun x _ => phase_smooth x)).sub (bg_smooth d R)

def mask (hφ : HasCompactSupport φ) (s : Finset (Space d)) (R : ℝ) : 𝓢(Space d,ℂ) :=
  (hφ.mul_right (f':=diff s R)).toSchwartzMap ((φ.smooth _).mul (diff_smooth s R))

theorem mask_eval (hφ : HasCompactSupport φ) (s : Finset (Space d)) (R : ℝ) (w : Space d) :
    mask hφ s R w = φ w * diff s R w := rfl

theorem int_sq (φ : 𝓢(Space d,ℂ)) : Integrable (fun w => ‖φ w‖^2) :=
  (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mp
    (φ.memLp 2 (by norm_num))

#print axioms mask_eval
#print axioms diff_smooth
end Sharpness.Packing.Horizon
