import HolExtend

/-! Integrating the bounded-frequency identities against a second bump isolates a fixed atom. -/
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

variable {D W C : ℝ} {m : Space d → Space d}

variable {h : Space d → ℂ} {v ξ : Space d}

variable {g : 𝓢(Space d,ℂ)}

def probe (φ g : 𝓢(Space d,ℂ)) (L : ℝ) (x : Space d) := ft φ x * ft g (L • x)

theorem phase_smul (L : ℝ) (v x : Space d) : phase (L • v) x = phase v (L • x) := by
  rw [phase,phase,real_inner_smul_left,real_inner_smul_right]

theorem sample_integral (hr : 0 < r) (hs : Separated r X) (φ g : 𝓢(Space d,ℂ)) (L : ℝ) :
    series X (probe φ g L) = ∫ v, modulated X φ (L • v) * g v := by
  let _ : Countable X := countable hr hs
  let F (x : X) (v : Space d) := ft φ x * (phase v (L • (x:Space d)) * g v)
  have hi (x : X) : Integrable (F x) :=
    (phase_integrable g (L • (x:Space d))).const_mul _
  have he (x : X) : ∫ v, ‖F x v‖ = ‖ft φ x‖ * ∫ v, ‖g v‖ := by
    simp only [F,norm_mul,phase_unit,one_mul,integral_const_mul]
  have ha : Summable (fun x : X => ∫ v, ‖F x v‖) := by
    simp only [he]
    exact (rapid_summable hr hs (ft φ)).norm.mul_right _
  have h₁ (x : X) : probe φ g L x = ∫ v, F x v := by
    rw [probe,ft_integral g,← integral_const_mul]
  have h₂ (v : Space d) : modulated X φ (L • v) * g v = ∑' x : X, F x v := by
    unfold modulated series
    rw [← tsum_mul_right]
    exact tsum_congr (fun x : X => by simp only [phase_smul,mul_assoc,F])
  unfold series
  rw [tsum_congr h₁,← show (fun v => ∑' x : X, F x v) = _ from (funext h₂).symm]
  exact integral_tsum_of_summable_integral_norm hi ha

theorem Detects.probe_eq (hd : Detects X Y L) (hr : 0 < r) (hs : Separated r X)
    (ht : Separated r Y) (hl : 0 < L) (hg : Bump g 1) :
    ∃ (δ : ℝ) (φ : 𝓢(Space d,ℂ)), Bump φ δ ∧
      series X (probe φ g L) = series Y (probe φ g L) := by
  obtain ⟨δ,φ,hφ,he⟩ := hd
  refine ⟨δ,φ,hφ,?_⟩
  rw [sample_integral hr hs,sample_integral hr ht]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  change modulated X φ (L • v) * g v = modulated Y φ (L • v) * g v
  by_cases hv : g v = 0
  · rw [hv,mul_zero,mul_zero]
  rw [he _ (by rw [norm_smul,Real.norm_of_nonneg hl.le]
               exact mul_le_of_le_one_right hl.le (hg.norm hv))]

#print axioms Detects.probe_eq
end Boundary
end Sharpness.Packing.Horizon
