import CirForm

/-! The real character of period one and cancellation for a reduced rational frequency. -/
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

def wave (t : ℝ) := Complex.exp ((t : ℂ) * (2 * π * Complex.I))
def chi (h : ℤ) (q : ℕ) (t : ℝ) := wave (h / (q:ℝ) * t)

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := by simp [wave,Complex.norm_exp]

theorem wave_add (t u : ℝ) : wave (t+u) = wave t * wave u := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_one (t : ℝ) : wave t = 1 ↔ ∃ j : ℤ, t = j := by
  have h : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [wave,Complex.exp_eq_one_iff]
  refine exists_congr fun j => ?_
  rw [mul_left_inj' h,← Complex.ofReal_intCast,Complex.ofReal_inj]

theorem chi_add (h : ℤ) (q : ℕ) (t u : ℝ) : chi h q (t+u) = chi h q t * chi h q u := by
  rw [chi,mul_add,wave_add];rfl

theorem chi_norm (h : ℤ) (q : ℕ) (t : ℝ) : ‖chi h q t‖ = 1 := wave_norm _

variable [NeZero q]

theorem chi_one (ht : Multiple q t) (h : ℤ) : chi h q t = 1 := by
  obtain ⟨k,rfl⟩ := ht
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  exact (wave_one _).mpr ⟨h*k,by push_cast;field_simp⟩

theorem chi_eq (ht : Multiple q (t-u)) (h : ℤ) : chi h q t = chi h q u := by
  calc
    _ = chi h q ((t-u)+u) := by rw [sub_add_cancel]
    _ = _ := by rw [chi_add,chi_one ht,one_mul]

theorem of_chi_one (hc : IsCoprime h (q:ℤ)) (ht : ∃ i : ℤ, t = i)
    (he : chi h q t = 1) : Multiple q t := by
  obtain ⟨i,rfl⟩ := ht
  obtain ⟨j,hj⟩ := (wave_one _).mp he
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [multiple_int]
  apply hc.symm.dvd_of_dvd_mul_left
  refine ⟨j,?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff hq,mul_comm (j:ℝ)] at hj
  exact_mod_cast hj

#print axioms wave_one
#print axioms chi_eq
#print axioms of_chi_one
end Sharpness.Packing.Periodic.Circle
