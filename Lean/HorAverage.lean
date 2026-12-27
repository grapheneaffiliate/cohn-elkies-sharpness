import HorDominance
import HorTail

/-! A single center works for an arbitrary prescribed finite list of spectral tests. -/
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

theorem small_common {α : Type} (t : Finset α) (D : α → Space d → ℂ)
    (hi : ∀ i ∈ t, Integrable (fun y => ‖D i y‖^2))
    (hR : 0 < R) (he : 0 < ε)
    (h : ∀ i ∈ t, (∫ y, ‖D i y‖^2) ≤ ε^2/((t.card:ℝ)+1) * vol d R) :
    ∃ y ∈ ball (0:Space d) R, ∀ i ∈ t, ‖D i y‖ < ε := by
  let g (y) := ∑ i ∈ t, ‖D i y‖^2
  have hg : Integrable g := integrable_finsetSum _ hi
  have hv : 0 < vol d R :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hR).ne' measure_ball_lt_top.ne
  have hl : (∫ y, g y) < vol d R * ε^2 := by
    unfold g
    rw [integral_finsetSum _ hi]
    refine (sum_le_sum h).trans_lt ?_
    rw [sum_const,nsmul_eq_mul]
    field_simp
    linarith
  by_contra! hn
  have hu := setIntegral_le_integral (s:=ball (0:Space d) R) hg
    (Eventually.of_forall fun _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have hh : (∫ _y in ball (0:Space d) R, ε^2) ≤ ∫ y in ball (0:Space d) R, g y := by
    apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      hg.integrableOn measurableSet_ball
    intro y hy
    obtain ⟨i,hit,hD⟩ := hn y hy
    exact (pow_le_pow_left₀ he.le hD 2).trans
      (single_le_sum (f:=fun j => ‖D j y‖^2) (fun _ _ => sq_nonneg _) hit)
  rw [setIntegral_const,smul_eq_mul] at hh
  exact hl.not_ge (hh.trans hu)

theorem Growing.common (G : Growing d r f) (hd : 0 < d) (hr : 0 < r)
    (hf : IntegrableOptimizer r f) (ha : ApproxOptimizer r f)
    (t : Finset (Test f)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ y ∈ ball (0:Space d) (G.R n/2), ∀ T ∈ t,
      ‖discrepancy T.φ (G.s n) (G.padded n) y‖ < ε := by
  obtain ⟨C,hC,hb⟩ := G.card_bound hr
  let a := ε^2/((t.card:ℝ)+1)
  have hp : 0 < a := by unfold a;positivity
  have ht := (eventually_all_finset t).mpr (fun T _ => T.quiet hd hf ha G (div_pos hp hC))
  filter_upwards [ht] with n hn
  refine small_common t (fun T => discrepancy T.φ (G.s n) (G.padded n))
    (fun T _ => (mask_energy T.compact _ _).1) (by linarith [G.size n]) he ?_
  intro T hT
  exact (hn T hT).le.trans ((mul_le_mul_of_nonneg_left (hb n) (div_pos hp hC).le).trans_eq
    (show a/C*(C*vol d (G.R n/2)) = a*vol d (G.R n/2) by field_simp))

#print axioms Growing.common
end Sharpness.Packing.Horizon
