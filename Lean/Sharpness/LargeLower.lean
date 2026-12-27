import Sharpness.LargeInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The left boundary inequality including the origin

Multiply the open-strip equation by the k linear factors from the
gamma recurrence before extending to the imaginary axis. Both gamma
arguments then have strictly positive real part at the boundary.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Sharpness.Mellin
open MeasureTheory Complex.HadamardThreeLines Filter Finset
open scoped Real Topology ComplexConjugate

variable {k : ℕ} {f : ℝ → ℂ} {R N : ℝ}

private theorem gamma_shift (w : ℂ) (hw : 0 < w.re) (m : ℕ) :
    Complex.Gamma (w+m) = (∏ j ∈ range m, (w+j)) * Complex.Gamma w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : w+m ≠ 0 := by
      intro h
      have ho : 0 < (w+m).re := by simp; positivity
      simp [h] at ho
    rw [Nat.cast_succ,← add_assoc,Complex.Gamma_add_one _ hm,ih,prod_range_succ]
    ring

private theorem gamma_factor (hk : 0 < k) (z : ℂ) (hz : 0 < z.re) :
    Complex.Gamma (k*z+k) = (k:ℂ)^k * stripPoly k z * Complex.Gamma (k*z) := by
  have h : 0 < ((k:ℂ)*z).re := by simp; positivity
  rw [gamma_shift _ h,stripPoly]
  have hh (j : ℕ) : (k:ℂ)*z + j = k * (z + ((j:ℝ)/k : ℝ)) := by
    push_cast
    field_simp
  simp only [hh,prod_mul_distrib,prod_const,card_range]

private theorem gamma_cont {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.Gamma z := by
  refine Complex.continuousAt_Gamma _ fun m h => ?_
  have : z.re ≤ 0 := by rw [h]; simp
  exact hz.not_ge this

private theorem edge_identity (hk : 0 < k)
    (hd : ∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (mellin f) s)
    (he : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      Complex.Gamma (k*(1-z)) * mellin f (2*k*z) =
        -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z) * mellin f (2*k*(1-z)))
    (z : ℂ) (hz : z.re = 0) :
    Complex.Gamma (k*(1-z)) * mellin f (2*k*z) * ((k:ℂ)^k * stripPoly k z) =
      -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z+k) * mellin f (2*k*(1-z)) := by
  let A := fun z : ℂ => Complex.Gamma (k*(1-z)) * mellin f (2*k*z) *
    ((k:ℂ)^k * stripPoly k z)
  let B := fun z : ℂ => -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z+k) * mellin f (2*k*(1-z))
  have hA : ContinuousAt A z := by
    have h1 : ContinuousAt (fun z : ℂ => Complex.Gamma (k*(1-z))) z :=
      (gamma_cont (show 0 < ((k:ℂ)*(1-z)).re by simp [hz]; positivity)).comp (f := fun z : ℂ => (k:ℂ)*(1-z)) (by fun_prop)
    have h2 : ContinuousAt (fun z : ℂ => mellin f (2*k*z)) z :=
      (hd _ (show 0 ≤ (2*(k:ℂ)*z).re by simp [Complex.mul_re,hz])).continuousAt.comp (f := fun z : ℂ => 2*(k:ℂ)*z) (by fun_prop)
    exact (h1.mul h2).mul (by unfold stripPoly; fun_prop)
  have hB : ContinuousAt B z := by
    have h1 : ContinuousAt (fun z : ℂ => Complex.Gamma (k*z+k)) z :=
      (gamma_cont (show 0 < ((k:ℂ)*z+k).re by simp [hz]; positivity)).comp (f := fun z : ℂ => (k:ℂ)*z+k) (by fun_prop)
    have h2 : ContinuousAt (fun z : ℂ => mellin f (2*k*(1-z))) z :=
      (hd _ (show 0 ≤ (2*(k:ℂ)*(1-z)).re by simp [Complex.mul_re,hz])).continuousAt.comp (f := fun z : ℂ => 2*(k:ℂ)*(1-z)) (by fun_prop)
    have h3 : ContinuousAt (fun z : ℂ => -(π:ℂ)^(k-2*k*z)) z := by
      simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      fun_prop
    exact (h3.mul h1).mul h2
  have ht : Tendsto (fun t : ℝ => z+t) (𝓝[>] (0:ℝ)) (𝓝 z) := by
    have hc : ContinuousAt (fun t : ℝ => z+t) (0:ℝ) := by fun_prop
    simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  refine tendsto_nhds_unique_of_eventuallyEq (hA.tendsto.comp ht) (hB.tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with t ht hu
  have h0 : 0 < (z+t).re := by simpa [hz] using (show 0 < t from ht)
  have h1 : (z+t).re < 1 := by simpa [hz] using (show t < 1 from hu)
  change A (z+t) = B (z+t)
  unfold A B
  rw [he _ h0 h1, gamma_factor hk _ h0]
  ring

private theorem cancel_edge (hk : 0 < k) {z : ℂ} (hz : z.re = 0)
    (he : Complex.Gamma (k*(1-z)) * mellin f (2*k*z) * ((k:ℂ)^k * stripPoly k z) =
      -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z+k) * mellin f (2*k*(1-z))) :
    ‖mellin f (2*k*z)‖ * ((k:ℝ)^k * ‖stripPoly k z‖) =
      π^k * ‖mellin f (2*k*(1-z))‖ := by
  have hp : 0 < ((k:ℂ)*(1-z)).re := by simp [hz]; positivity
  have hconj : (k:ℂ)*z+k = conj ((k:ℂ)*(1-z)) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hz]
  have hn : ‖(π:ℂ)^(k-2*k*z)‖ = π^k := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp [Complex.mul_re,hz]
  have h := congrArg norm he
  simp only [norm_mul,norm_neg,hn,norm_pow,Complex.norm_natCast,hconj,
    Complex.Gamma_conj,Complex.norm_conj] at h
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp))
  linear_combination h

theorem scaled_lower (hk : 0 < k) (hR : 0 < R) (hr : R^2 = 9*(2*k:ℝ)/100)
    (hN : 0 < N)
    (hd : ∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (mellin f) s)
    (he : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      Complex.Gamma (k*(1-z)) * mellin f (2*k*z) =
        -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z) * mellin f (2*k*(1-z)))
    (h1 : ∀ z : ℂ, z.re = 1 → ‖scaledMellin k R N f z‖ ≤ 1)
    (z : ℂ) (hz : z.re = 0) :
    ‖scaledMellin k R N f z‖ * ‖stripPoly k z‖ ≤ stripBase^k := by
  have ha := cancel_edge hk hz (edge_identity hk hd he z hz)
  have hb := h1 (1-z) (by simp [hz])
  have hp := stripBase_pos
  have ht : (2*(k:ℂ)*(1-z)).re = ((2*k:ℕ):ℝ) := by simp [Complex.mul_re,hz]
  have hu : (2*(k:ℂ)*(1-(1-z))).re = 0 := by simp [Complex.mul_re,hz]
  rw [scaledMellin,norm_div,norm_mul,Complex.norm_of_nonneg hN.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hR,hu,Real.rpow_zero,one_mul] at hb
  rw [scaledMellin,norm_div,norm_mul,Complex.norm_of_nonneg hN.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hR,ht,Real.rpow_natCast,pow_mul]
  have hc : stripBase^k * (k:ℝ)^k = (R^2)^k * π^k := by
    rw [← mul_pow,← mul_pow,hr,stripBase]
    congr 1
    ring
  apply (mul_le_mul_iff_left₀ (pow_pos (show 0 < (k:ℝ) by positivity) k)).mp
  calc
    _ = (R^2)^k * (‖mellin f (2*k*z)‖ * ((k:ℝ)^k * ‖stripPoly k z‖)) / N := by ring
    _ = (R^2)^k * π^k * (‖mellin f (2*k*(1-z))‖ / N) := by rw [ha]; ring
    _ ≤ _ := by rw [← hc]; exact mul_le_of_le_one_right (by positivity) hb

#print axioms scaled_lower

end Sharpness.Mellin
