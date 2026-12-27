import CirIntegral
import CirPositive

/-! The full normalized moment has a strictly positive leading lower bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

theorem lower_order (hd : 5 ≤ d) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, R^2 * (C * R^nu d) ≤ ε * R^d := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr (nu_gt hd))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds hε)] with R hR ht
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht.le (pow_nonneg hR.le d))
  rw [← rpow_twice d hR.le,neg_sub,Real.rpow_sub hR]
  norm_num only [Real.rpow_two]
  have hu : 0 < R^nu d := by positivity
  field_simp

theorem dominance (hd : 5 ≤ d) :
    ∃ (t ε : ℝ) (m : ℕ), 0 < t ∧ 0 < ε ∧
      ∀ {B : Basis (Fin d) ℝ (Space d)} {a : ℝ} {x : Space d} {n K : ℕ},
      Sieve (lattice B) a x n K → Clears n m →
        ∀ᶠ R : ℝ in atTop, ε * factor d a * R^d < (moment B a x R t).re := by
  obtain ⟨t,ht,hp⟩ := arch_positive hd
  let e := (projected d t).re / 4
  have he : 0 < e := by unfold e;positivity
  obtain ⟨m,hm⟩ := arcs_small_on hd he
  refine ⟨t,e,m,ht,he,?_⟩
  intro B a x n K hs hc
  have hf := factor_pos d hs.form.pos
  obtain ⟨C,_,hC⟩ := moment_bound hd hs hc t
  have hl : Tendsto (fun R => (windowed d R t).re) atTop (𝓝 (projected d t).re) :=
    (Complex.continuous_re.tendsto _).comp (domain_tendsto (projected_int hd t))
  have h₁ : 3*e < (projected d t).re := by unfold e;linarith
  filter_upwards [hl.eventually (lt_mem_nhds h₁),lower_order hd C (mul_pos he hf),
    eventually_ge_atTop 4] with R hw hsmall h4
  have hr : 0 < R := by linarith
  have hF : 0 < factor d a * R^d := by positivity
  have h₃ := mul_lt_mul_of_pos_left hw hF
  have h₂ := mul_le_mul_of_nonneg_left (hm R (domain R)) hF.le
  linarith only [h₃, h₂, hsmall, hC R h4]

#print axioms lower_order
#print axioms dominance
end Sharpness.Packing.Periodic.Circle
