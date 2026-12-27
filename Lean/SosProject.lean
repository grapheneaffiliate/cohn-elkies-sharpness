import SosHarm
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Projection of a power of the scalar product onto its harmonic part.
The projection acts on all functions, with the specified formula on
polynomials. This gives positivity for arbitrary real point weights. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Sharpness.Packing.CdLS
open Finset
variable {d k : ℕ} {c : ℕ → ℝ}

def project (k : ℕ) (c : ℕ → ℝ) (x : Vec d) : (Vec d → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ j ∈ range (k/2+1), (c j / factor k j * size x^j) * lapN d j f x
  map_add' f g := by simp only [map_add,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' s f := by
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem kernel_symm (x y : Vec d) : kernel k c x y = kernel k c y x := by
  simp only [kernel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,direction]
  simp_rw [dot_comm y x,mul_comm (size y) (size x)]

theorem project_dot (k : ℕ) (c : ℕ → ℝ) (x y : Vec d) :
    project k c x (fun z => dot z y ^ k) = kernel k c y x := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,lapN_dot,Pi.smul_apply,smul_eq_mul,
    kernel,Finset.sum_apply,direction,mul_pow]
  refine sum_congr rfl fun j hj => ?_
  have hf := factor_pos k j (by rw [mem_range] at hj;omega)
  field_simp

theorem project_kernel (hc : harmonic d k c) (x y : Vec d) :
    project k c x (kernel k c y) = c 0 * kernel k c y x := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [factor,lapN]
  · intro j _ hn
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [lapN_kernel hc y l]
    simp

theorem power_positive (L : (Vec d → ℝ) →ₗ[ℝ] ℝ) (k : ℕ) :
    0 ≤ L (fun x => L (fun y => dot x y ^ k)) := by
  let f (i : Fin k → Fin d) (x : Vec d) := ∏ j, x (i j)
  have e (x y : Vec d) : dot x y^k = ∑ i, f i x * f i y := by
    have h := Fintype.prod_sum (κ := fun _ : Fin k => Fin d)
      (fun _ i => x i * y i)
    simpa only [f,dot,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] using h
  have g (x : Vec d) : L (fun y => dot x y ^ k) = ∑ i, L (f i) * f i x := by
    have he : (fun y => dot x y ^ k) = ∑ i, f i x • f i := by
      funext y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e]
    rw [he,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
  have he : (fun x => L (fun y => dot x y ^ k)) = ∑ i, L (f i) • f i := by
    funext x
    simp only [g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_sum]
  exact sum_nonneg fun i _ => by rw [map_smul,smul_eq_mul];exact mul_self_nonneg _

variable {ι : Type} (s : Finset ι) (v : ι → Vec d) (w : ι → ℝ)

theorem kernel_positive (hc : harmonic d k c) (h0 : 0 < c 0) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * kernel k c (v j) (v i) := by
  let L : (Vec d → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ s, w i • project k c (v i)
  have ha : (fun x => L (fun y => dot x y ^ k)) =
      ∑ j ∈ s, w j • kernel k c (v j) := by
    funext x
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.smul_apply]
    refine sum_congr rfl fun j _ => ?_
    have e : (fun y => dot x y ^ k) = (fun y => dot y x ^ k) := by
      funext y;rw [dot_comm]
    rw [e,project_dot]
    rw [kernel_symm x]
  have hp := power_positive L k
  rw [ha] at hp
  apply nonneg_of_mul_nonneg_left _ h0
  convert hp using 1
  simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum,map_smul,
    project_kernel hc,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [kernel_symm (v j) (v i)]
  ring

#print axioms project_kernel
#print axioms power_positive
#print axioms kernel_positive
end Sharpness.Packing.CdLS
