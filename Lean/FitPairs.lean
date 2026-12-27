import FitPairLower

/-! Uniformly small distortion on all pairs in the central subball. -/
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

theorem uniform_pairs (P : Params) (d : ℕ) (ha : 0 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ Y : State d P, ∀ t, Exact Y t → L ≤ Y.R →
      ∀ x ∈ coreSet Y, ∀ y ∈ coreSet Y, |distortion Y t x y| < a := by
  let b := share P d a * (share P d (a/2)*(a/8))
  have hb : 0 < b :=
    mul_pos (share_pos _ _ ha) (mul_pos (share_pos _ _ (half_pos ha)) (by positivity))
  let V := vol d (1/4)
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  let ε := b/(V+1)
  have he : 0 < ε := div_pos hb (by positivity)
  have he' : V*ε < b := by
    have hh : ε * (V+1) = b := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hh]
  obtain ⟨M,hM,hh⟩ := uniform_segments P d he
  let H := (2*(P.r/4)+4)/(a/8)
  have hr := P.hr
  have hH : 0 < H := by unfold H;positivity
  refine ⟨M+64*P.r+4+H,by positivity,?_⟩
  intro Y t e hY x hx y hy
  have h₁ := avg_bound (hh Y e.long (by linarith))
  by_contra! hl
  have hρ : 2*ρ Y + 4/Y.R ≤ a/8 := by
    rw [ρ,← mul_div_assoc,← add_div,div_le_iff₀ Y.pos,mul_comm (a/8)]
    exact (div_le_iff₀ (by positivity : 0 < a/8)).mp (show H ≤ Y.R by linarith)
  exact he'.not_ge ((pair_lower e (by linarith) (by linarith) hx hy ha hρ hl).trans h₁)

#print axioms uniform_pairs
end RigidPair
end Sharpness.Packing.Rigid
