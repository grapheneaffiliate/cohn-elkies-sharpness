import HolRapid
import HolWave

/-! Exponential matching absorbs the growth of a complex modulation on the negative side. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

def term (φ : 𝓢(Space d,ℂ)) (e x : Space d) (z : ℂ) := φ x * wave z ⟪e,x⟫

theorem term_diff (φ : 𝓢(Space d,ℂ)) (e x : Space d) :
    Differentiable ℂ (term φ e x) := by
  unfold term wave rate
  fun_prop

theorem term_real (φ : 𝓢(Space d,ℂ)) (e x : Space d) (a : ℝ) :
    term φ e x a = φ x * phase (a • e) x := by rw [term,wave_real]

theorem term_summable (hr : 0 < r) (hs : Separated r X)
    (φ : 𝓢(Space d,ℂ)) (e : Space d) (a : ℝ) :
    Summable (fun x : X => term φ e x a) := by
  apply Summable.of_norm
  simp only [term_real,norm_mul,phase_unit,mul_one]
  exact (rapid_summable hr hs φ).norm

theorem product_change (A B E F : ℂ) :
    ‖A*E-B*F‖ ≤ ‖B-A‖*‖F‖ + ‖A‖*‖F-E‖ := by
  rw [show A*E-B*F = - ((B-A)*F + A*(F-E)) by ring,norm_neg]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])

theorem paired_bound (φ : 𝓢(Space d,ℂ)) (he : ‖e‖ = 1) (b : ℝ)
    (hl : 0 < L) (hm : 0 < M) : ∃ C : ℝ, 0 < C ∧
    ∀ (x y : Space d), ⟪e,x⟫ ≤ 0 → dist x y ≤ 1 → growth b (1-⟪e,x⟫)*dist x y ≤ M →
    ∀ z ∈ band b, ‖z‖ ≤ L → ‖term φ e x z-term φ e y z‖ ≤ C*wt x := by
  obtain ⟨C,hC,h⟩ := rapid_change φ
  obtain ⟨D,hD,h'⟩ := rapid_wt φ
  refine ⟨(C+D*(2*π*L))*M,by positivity,fun x y hx hy hM z hz hL => ?_⟩
  have hw := height_change he x y
  have h₁ : ‖wave z ⟪e,y⟫‖ ≤ growth b (1-⟪e,x⟫) :=
    wave_le hz (by linarith) (by linarith [(abs_le.mp (hw.trans hy)).1])
  have hg := growth_pos b (1-⟪e,x⟫)
  have hx' := wt_pos x
  have h₂ := (wave_change hz hL hx (hw.trans hy)).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  refine (product_change _ _ _ _).trans ?_
  refine (add_le_add (mul_le_mul (h _ _ hy) h₁ (norm_nonneg _) (by positivity))
    (mul_le_mul (h' x) h₂ (norm_nonneg _) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM
      (show 0 ≤ C+D*(2*π*L) by positivity)) hx'.le)
  exact le_of_eq (by ring)

#print axioms paired_bound
end Boundary
end Sharpness.Packing.Horizon
