import SosLap

/-! A finite recurrence for the vanishing of the Laplacian. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open Finset
variable {d k : ℕ} {c : ℕ → ℝ}

def direction (k j : ℕ) (y x : Vec d) := (size x * size y)^j * dot x y^(k-2*j)
def nextDir (k j : ℕ) (y x : Vec d) := size y^(j+1) * size x^j * dot x y^(k-2*(j+1))

theorem lap_direction (k j : ℕ) (y : Vec d) :
    lap d (direction k j y) =
    U d j (k-2*j) • nextDir k (j-1) y + V (k-2*j) • nextDir k j y := by
  have h : direction k j y = size y^j • (fun x => size x^j * dot x y ^ (k-2*j)) := by
    funext x
    simp only [direction,Pi.smul_apply,smul_eq_mul,mul_pow]
    ring
  rw [h,map_smul]
  funext x
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,lap_pow,nextDir,
    show k-2*(j+1)=k-2*j-2 by omega]
  cases j with
  | zero => simp [U]; ring
  | succ j =>
    rw [Nat.add_sub_cancel]
    simp only [pow_succ]
    ring

def harmonic (d k : ℕ) (c : ℕ → ℝ) :=
  ∀ j, j < k/2 → c j * V (k-2*j) + c (j+1) * U d (j+1) (k-2*(j+1)) = 0

def kernel (k : ℕ) (c : ℕ → ℝ) (y : Vec d) : Vec d → ℝ :=
  ∑ j ∈ range (k/2+1), c j • direction k j y

theorem lap_kernel (hc : harmonic d k c) (y : Vec d) : lap d (kernel k c y) = 0 := by
  rw [kernel,map_sum]
  simp_rw [map_smul,lap_direction,smul_add,smul_smul]
  rw [sum_add_distrib,sum_range_succ',sum_range_succ]
  have ht : V (k-2*(k/2)) = 0 := by
    rcases (show k-2*(k/2) = 0 ∨ k-2*(k/2) = 1 by omega) with h|h <;> simp [V,h]
  have hz (m : ℕ) : U d 0 m = 0 := by simp [U]
  simp only [hz,ht,mul_zero,zero_smul,add_zero,Nat.add_sub_cancel]
  rw [add_comm,← sum_add_distrib]
  refine sum_eq_zero fun j hj => ?_
  rw [← add_smul,hc j (mem_range.mp hj),zero_smul]

def lapN (d : ℕ) : ℕ → (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)
  | 0 => LinearMap.id
  | j+1 => (lap d).comp (lapN d j)

def factor (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => factor k j * V (k-2*j)

theorem factor_pos (k j : ℕ) (h : j ≤ k/2) : 0 < factor k j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    have h₁ : (1:ℝ) < ↑(k-2*j) := by exact_mod_cast (by omega : 1 < k-2*j)
    rw [factor,V]
    exact mul_pos (ih (by omega)) (mul_pos (by linarith) (by linarith))

theorem lap_dot (y : Vec d) (m : ℕ) :
    lap d (fun x => dot x y ^ m) = (V m * size y) • fun x => dot x y ^ (m-2) := by
  funext x
  have h := lap_pow y 0 m x
  simp only [pow_zero,one_mul,U,Nat.cast_zero,mul_zero,zero_mul,zero_add,mul_one] at h
  rw [h]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem lapN_dot (k j : ℕ) (y : Vec d) :
    lapN d j (fun x => dot x y ^ k) =
    (factor k j * size y ^ j) • (fun x => dot x y ^ (k-2*j)) := by
  induction j with
  | zero => simp [lapN,factor]
  | succ j ih =>
    rw [lapN,LinearMap.comp_apply,ih,map_smul,lap_dot,smul_smul,factor,pow_succ,
      show k-2*(j+1)=k-2*j-2 by omega]
    congr 1
    ring

theorem lapN_kernel (hc : harmonic d k c) (y : Vec d) (j : ℕ) :
    lapN d (j+1) (kernel k c y) = 0 := by
  induction j with
  | zero => exact lap_kernel hc y
  | succ j ih => rw [lapN,LinearMap.comp_apply,ih,map_zero]

#print axioms lap_kernel
#print axioms lapN_kernel
#print axioms lapN_dot
end Sharpness.Packing.CdLS
