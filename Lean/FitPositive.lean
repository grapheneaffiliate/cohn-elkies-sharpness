import FitTile
import FitPairIntegral

/-! A large harmonic value yields a positive geometric contribution to an integral. -/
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

def share (P : Params) (d : ℕ) (a : ℝ) :=
  ((P.r/4)^d * vol d 1) * (a/2 * (1/32))^d / (Support.diameter P d (8*2))^d

theorem share_pos (P : Params) (d : ℕ) (ha : 0 < a) : 0 < share P d a := by
  have h₁ := vpos d
  have h₂ := Support.pos P d (by norm_num : 0 < (8:ℝ)*2)
  have hr := P.hr
  unfold share
  positivity

theorem scaled_count {m : ℕ} (h : (a/2 * (Y.R/32))^d ≤
    m * (Support.diameter P d (8*2))^d) :
    share P d a ≤ (ρ Y)^d * vol d 1 * m := by
  have h₁ := vpos d
  have h₂ := Support.pos P d (by norm_num : 0 < (8:ℝ)*2)
  have hr := P.hr
  have hR := Y.pos
  unfold share ρ
  rw [div_le_iff₀ (pow_pos h₂ d)]
  have h₃ := mul_le_mul_of_nonneg_left h (show 0 ≤ (P.r/4 / Y.R)^d * vol d 1 by positivity)
  rw [← mul_assoc _ (m:ℝ)] at h₃
  refine le_trans ?_ h₃
  rw [mul_right_comm _ (vol d 1),mul_right_comm _ (vol d 1) ((a/2*(Y.R/32))^d),
    ← mul_pow,← mul_pow]
  exact le_of_eq (by congr 2;field_simp)

theorem positive {F E : Space d → ℝ} (hR : 64*P.r ≤ Y.R)
    (hx : x ∈ coreSet Y) (ha : 0 < a) (hb : 0 < b)
    (hF : Harmonic P.r Y.s F Y.p (6*Y.R)) (hm : ∀ y ∈ nearSet Y, F y ≤ 2)
    (hx' : a ≤ F x) (hc : dist c Y.p ≤ Y.R/16)
    (hi : IntegrableOn E (smallBall d)) (hn : ∀ z, 0 ≤ E z)
    (he : ∀ y ∈ nearSet Y, a/2 ≤ F y → ∀ z ∈ ball (scale Y c y) (ρ Y), b ≤ E z) :
    share P d a * b ≤ ∫ z in smallBall d, E z := by
  have hx₁ := (in_window.mp hx).2
  have hp := Y.pos
  have h₁ : dist x Y.p + Y.R/32 ≤ 6*Y.R := by linarith
  have h₂ : window Y.s x (Y.R/32) ⊆ nearSet Y := window_mono (by linarith)
  let I := (window Y.s x (Y.R/32/2)).filter (fun y => a/2 ≤ F y)
  have hk := Support.many (Y.good.mono h₁)
    (fun _ hy => hF _ (window_mono h₁ hy)) (by linarith) (in_window.mp hx).1 ha hx'
    (fun y hy => hm y (h₂ hy))
  have H : share P d a ≤ (ρ Y)^d * vol d 1 * I.card := scaled_count hk
  have hI : I ⊆ nearSet Y :=
    (filter_subset _ _).trans (window_mono (by linarith))
  refine (mul_le_mul_of_nonneg_right H hb.le).trans ?_
  rw [mul_assoc _ (I.card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sample_sum I (scale Y c) (fun _ => b) (rho_pos Y) hi hn
    (fun _ hy _ hz h => scale_sep (in_window.mp (hI hy)).1 (in_window.mp (hI hz)).1 h c)
    (fun _ hy => in_small (hI hy) hc) (fun _ hy => he _ (hI hy) (mem_filter.mp hy).2)

#print axioms positive
end RigidPair
end Sharpness.Packing.Rigid
