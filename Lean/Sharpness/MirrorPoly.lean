import Sharpness.MirrorScale
import Sharpness.LargeStrip

/-! Two consecutive reflections of the gamma factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Sharpness.Mellin.Mirror
open Finset

def H (k : ℕ) (z : ℂ) := stripPoly k z * stripPoly k (2+z)

theorem atom_sq (z : ℂ) (x : ℝ) :
    ‖z+x‖^2 = (z.re+x)^2 + z.im^2 := by
  rw [Complex.sq_norm];simp [Complex.normSq_apply,sq]

theorem Ppos (k : ℕ) {z : ℂ} (hz : 0 < z.re) : 0 < ‖stripPoly k z‖ := by
  rw [stripPoly,norm_prod]
  apply prod_pos
  intro j hj
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.ofReal_re]
  positivity

theorem Hpos (k : ℕ) {z : ℂ} (hz : 0 < z.re) : 0 < ‖H k z‖ := by
  rw [H,norm_mul]
  exact mul_pos (Ppos _ hz) (Ppos _ (by simp;linarith))

private theorem poly_le (k : ℕ) {z w : ℂ} (hz : 0 ≤ z.re) (hr : z.re ≤ w.re)
    (hi : z.im^2 = w.im^2) : ‖stripPoly k z‖ ≤ ‖stripPoly k w‖ := by
  simp only [stripPoly,norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), atom_sq,atom_sq,hi]
  gcongr

theorem H_le (k : ℕ) {z : ℂ} (hz : 0 ≤ z.re) (hu : z.re ≤ 1) :
    ‖H k z‖ ≤ ‖H k (2-z)‖ := by
  rw [H,H,norm_mul,norm_mul]
  exact mul_le_mul (poly_le k hz (by simp;linarith) (by simp))
    (poly_le k (by simp;linarith) (by simp;linarith) (by simp)) (by positivity) (by positivity)

theorem equal_boundary (k : ℕ) {z : ℂ} (hz : z.re = 0) :
    ‖stripPoly k (2+z)‖ = ‖stripPoly k (2-z)‖ := by
  apply le_antisymm <;> apply poly_le <;> simp [hz]

theorem lower_boundary {k : ℕ} (hk : 20 ≤ k) {z : ℂ} (hz : z.re = 0) :
    stripFactor k 4 * (1+z.im^2/25)^10 ≤ ‖stripPoly k (2+(2-z))‖ := by
  let t := Real.sqrt (1+z.im^2/25)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by simp; positivity)
  have ht' : t^2 = 1+z.im^2/25 := Real.sq_sqrt (by positivity)
  rw [← ht',← pow_mul,stripPoly,norm_prod]
  have ha := stripFactor_pos k (show (0:ℝ) < 4 by norm_num)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hk) ha.le).trans ?_
  unfold stripFactor
  rw [show t^k = ∏ _ ∈ range k, t by simp,← prod_mul_distrib]
  have ht0 := zero_le_one.trans ht
  refine prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
  have hp : 0 ≤ (j:ℝ)/k := by positivity
  have hu : (j:ℝ)/k ≤ 1 := by
    have hpk : 0 < k := by omega
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (mem_range.mp hj).le
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow,ht',atom_sq]
  have he := mul_le_mul_of_nonneg_right
    (show (4 + (j:ℝ)/k)^2 ≤ 25 by nlinarith) (sq_nonneg z.im)
  simp only [Complex.add_re,Complex.sub_re,show (2:ℂ).re = 2 by norm_num,hz,Complex.add_im,show (2:ℂ).im = 0 by norm_num,
    Complex.sub_im]
  linarith only [he]

theorem blocks_true (k : ℕ) {z : ℂ} (hz : z.re = 1/2) :
    blocks k true (z.im^2) = (‖H k z‖ * cap k (3/2))^2 := by
  simp only [blocks,H,cap,norm_mul,stripPoly,norm_prod,stripFactor,← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl (fun j _ => ?_)
  simp only [block,piece,ite_true,mul_pow,atom_sq,Complex.add_re,Complex.add_im,
    show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,hz]
  ring

theorem blocks_false (k : ℕ) {z : ℂ} (hz : z.re = 1/2) :
    blocks k false (z.im^2) = (‖H k (2-z)‖ * cap k (1/2))^2 := by
  simp only [blocks,H,cap,norm_mul,stripPoly,norm_prod,stripFactor,← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl (fun j _ => ?_)
  simp only [block,piece,Bool.false_eq_true,ite_false,mul_pow,atom_sq,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,hz]
  ring

#print axioms H_le
#print axioms lower_boundary
#print axioms blocks_true
#print axioms blocks_false
end Sharpness.Mellin.Mirror
