import Sharpness.Discriminant

/-!
# Multiplying an integer jet by the discriminant

The first and second coordinates are ordinary formal series. In each
coordinate 1728 times the shift is the difference of two monomial rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Sharpness.JetRank

open Finset PowerSeries

def part (der : Bool) : ℤ × ℤ →+ ℤ where
  toFun x := if der then x.2 else x.1
  map_zero' := by cases der <;> rfl
  map_add' := by intro x y; cases der <;> rfl

noncomputable def project (der : Bool) (f : Row) : ZSeries :=
  PowerSeries.mk (fun i => part der (f i))

theorem project_coeff (der : Bool) (f : Row) (i : ℕ) :
    coeff i (project der f) = part der (f i) := coeff_mk _ _

theorem project_shift (der : Bool) (f : Row) :
    project der (shift disc f) = project der f * PowerSeries.mk disc := by
  apply PowerSeries.ext
  intro i
  rw [project_coeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [project_coeff, coeff_mk]
  cases i with
  | zero => simp [shift, disc_head.1]
  | succ j =>
    rw [Finset.sum_range_succ, Nat.sub_self, disc_head.1, mul_zero, add_zero,
      Finset.sum_range_succ, show j.succ - j = 1 by omega, disc_head.2.1, mul_one, add_comm _ (part der (f j))]
    simp only [shift, map_add, map_sum, scalar]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]

def mono (a b c : ℕ) : Row := combine [⟨1,a,b,c⟩]

noncomputable def e2factor (der : Bool) (a : ℕ) : ZSeries :=
  if der then PowerSeries.C (a:ℤ) * (PowerSeries.mk e2)^(a-1) else (PowerSeries.mk e2)^a

theorem project_mono (der : Bool) (a b c : ℕ) :
    project der (mono a b c) =
      e2factor der a * ((PowerSeries.mk e4)^b * (PowerSeries.mk e6)^c) := by
  unfold e2factor
  rw [← series_pow, ← series_pow, ← series_pow, ← series_pow, ← series_mul]
  apply PowerSeries.ext
  intro i
  cases der
  · simp only [Bool.false_eq_true, ite_false, project_coeff, ← series_mul, coeff_mk]
    simp [part, mono, combine, term]
  · rw [ite_eq_left rfl, mul_assoc, coeff_C_mul, ← series_mul, coeff_mk, project_coeff]
    simp [part, mono, combine, term]

theorem project_relation (der : Bool) (a b c : ℕ) :
    1728 * project der (shift disc (mono a b c)) =
      project der (mono a (b+3) c) - project der (mono a b (c+2)) := by
  rw [project_shift, mul_left_comm, disc_identity, project_mono, project_mono, project_mono,
      pow_add, pow_add]
  ring

theorem mono_relation (a b c i : ℕ) :
    (1728 : ℤ) • shift disc (mono a b c) i =
      mono a (b+3) c i - mono a b (c+2) i := by
  have hr (der : Bool) := congrArg (coeff i) (project_relation der a b c)
  have h (der : Bool) :
      part der ((1728 : ℤ) • shift disc (mono a b c) i) =
        part der (mono a (b+3) c i - mono a b (c+2) i) := by
    specialize hr der
    rw [map_sub, coeff_num, project_coeff, project_coeff, project_coeff] at hr
    rw [map_zsmul, zsmul_eq_mul, map_sub]
    exact hr
  exact Prod.ext (h false) (h true)

#print axioms project_coeff
#print axioms project_shift
#print axioms project_mono
#print axioms project_relation
#print axioms mono_relation
end Sharpness.JetRank
