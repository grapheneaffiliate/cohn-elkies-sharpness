import HolTrace

/-! The Fourier phase along a complex line, with explicit growth in the signed height. -/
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

def rate (z : ℂ) := ((-2*π : ℝ):ℂ) * Complex.I * z
def wave (z : ℂ) (t : ℝ) := Complex.exp (rate z * t)

theorem rate_norm (z : ℂ) : ‖rate z‖ = 2*π*‖z‖ := by
  rw [rate,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos]

theorem wave_norm (z : ℂ) (t : ℝ) : ‖wave z t‖ = Real.exp (2*π*z.im*t) := by
  rw [wave,Complex.norm_exp]
  congr 1
  simp [rate]

theorem wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave,rate]

theorem wave_real (a : ℝ) (x e : Space d) : wave a ⟪e,x⟫ = phase (a • e) x := by
  rw [phase,real_inner_smul_left,wave,rate]
  congr 1
  push_cast
  ring

def growth (b M : ℝ) := Real.exp (2*π*b*M)

theorem growth_pos (b M : ℝ) : 0 < growth b M := Real.exp_pos _

theorem wave_le (hz : z ∈ band b) (hm : 0 ≤ M) (ht : -M ≤ t) :
    ‖wave z t‖ ≤ growth b M := by
  rw [wave_norm,growth,Real.exp_le_exp]
  have h : z.im*t ≤ b*M := by
    linarith only [mul_nonpos_of_nonpos_of_nonneg hz.2 (show 0 ≤ t+M by linarith),
      mul_le_mul_of_nonneg_right hz.1 hm]
  rw [mul_assoc (2*π),mul_assoc (2*π)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem wave_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (wave z) (wave z t * rate z) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x:=t)
  simpa only [mul_one,wave] using! (h.const_mul (rate z)).cexp

theorem wave_change (hz : z ∈ band b) (hl : ‖z‖ ≤ L) (ht : t ≤ 0)
    (hs : |s₁-t| ≤ 1) :
    ‖wave z s₁ - wave z t‖ ≤ (growth b (1-t) * (2*π*L)) * |s₁-t| := by
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=wave z) (f':=fun u => wave z u * rate z)
    (fun u _ => (wave_deriv z u).hasDerivWithinAt) ?_ (convex_closedBall t 1)
    (mem_closedBall_self zero_le_one) (by rwa [mem_closedBall,Real.dist_eq])
  intro u hu
  rw [mem_closedBall,Real.dist_eq] at hu
  rw [norm_mul]
  exact mul_le_mul (wave_le hz (by linarith) (by linarith [(abs_le.mp hu).1]))
    ((rate_norm _).le.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    (norm_nonneg _) (growth_pos _ _).le

#print axioms wave_change
end Boundary
end Sharpness.Packing.Horizon
