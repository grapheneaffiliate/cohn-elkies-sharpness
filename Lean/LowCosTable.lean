import LowCosError
import LowAction

/-! All unreduced frequencies are covered by the checked cosine table. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Sharpness.Packing.Li.Pack
open Real

def close (m D j : ℕ) (z : ℤ) : Bool :=
  let H := denom (per m)
  let N := quadZ (numer (freq j) (per m)) H
  decide ((-↑D : ℤ) ≤ z ∧ z ≤ D ∧
    -((H:ℤ)^4) ≤ z*(H:ℤ)^4 - (D:ℤ)*N ∧ z*(H:ℤ)^4 - (D:ℤ)*N ≤ (H:ℤ)^4)

def tableOk (m D : ℕ) (Q : List ℤ) : Bool :=
  (List.range (m/2+1)).all (fun j => close m D j (Q[j]?.getD 0))

theorem mirror_le (m k : ℕ) : mirror m k ≤ m/2 := by
  unfold mirror
  omega

theorem mirror_cos {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    cos (phaseVal m (mirror m a * b)) = cos (phaseVal m (a*b)) := by
  have hcast := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (Nat.mod_add_div a m)
  simp only [Nat.cast_add,Nat.cast_mul] at hcast
  have he : phaseVal m (a*b) = phaseVal m (a%m*b) + ((a/m*b:ℕ):ℝ) * (2*π) := by
    unfold phaseVal
    push_cast
    field_simp
    linear_combination b*hcast.symm
  rw [he,cos_add_nat_mul_two_pi,mirror]
  rcases le_total (a%m) (m-a%m) with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht]
    have hu : a%m ≤ m := (Nat.mod_lt _ hm).le
    have hc : phaseVal m ((m-a%m)*b) = (b:ℝ)*(2*π) - phaseVal m (a%m*b) := by
      unfold phaseVal
      rw [Nat.cast_mul,Nat.cast_sub hu,Nat.cast_mul]
      field_simp
    rw [hc,cos_nat_mul_two_pi_sub]

theorem close_spec {m D j : ℕ} {z : ℤ} (hm : 0 < m) (hj : j ≤ m/2) (hD : D ≤ 2^52)
    (hz : close m D j z = true) :
    |z| ≤ D ∧ |(z:ℝ) - D*cos (phaseVal m j)| ≤ 2 := by
  let H := denom (per m)
  let N := quadZ (numer (freq j) (per m)) H
  have h : (-↑D : ℤ) ≤ z ∧ z ≤ D ∧
      -((H:ℤ)^4) ≤ z*(H:ℤ)^4 - (D:ℤ)*N ∧ z*(H:ℤ)^4 - (D:ℤ)*N ≤ (H:ℤ)^4 :=
    of_decide_eq_true hz
  refine ⟨abs_le.mpr ⟨h.1,h.2.1⟩,?_⟩
  have hp : 0 < H := Nat.mul_pos (Nat.factorial_pos _) (pow_pos (quarter_bounds hm hj).1 _)
  have hb : |(z:ℝ) - D*((N:ℝ)/(H:ℝ)^4)| ≤ 1 := by
    rw [← mul_div_assoc,sub_div' (by positivity : (H:ℝ)^4 ≠ 0),
        abs_div,abs_of_pos (by positivity : (0:ℝ)<(H:ℝ)^4),div_le_one (by positivity),abs_le]
    exact_mod_cast h.2.2
  have hc : |D*((N:ℝ)/(H:ℝ)^4) - D*cos (phaseVal m j)| ≤ 1 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
    have hs : (D:ℝ) ≤ 2^52 := by exact_mod_cast hD
    exact (mul_le_mul hs (cos_bound hm hj) (abs_nonneg _) (by positivity)).trans (by norm_num)
  linarith [abs_sub_le (z:ℝ) (D*((N:ℝ)/(H:ℝ)^4)) (D*cos (phaseVal m j))]

theorem table_spec {m D : ℕ} {Q : List ℤ} (hm : 0 < m) (hD : D ≤ 2^52)
    (h : tableOk m D Q = true) (a b : ℕ) :
    |cmat m Q a b| ≤ D ∧ |(cmat m Q a b:ℝ) - D*cos (phaseVal m (a*b))| ≤ 2 := by
  have hc := close_spec hm (mirror_le m (a*b)) hD (z:=cmat m Q a b)
    (List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le (mirror_le m (a*b)))))
  have he := mirror_cos hm (a*b) 1
  rw [mul_one,mul_one] at he
  rwa [he] at hc

#print axioms mirror_cos
#print axioms close_spec
#print axioms table_spec
end Sharpness.Packing.Li.Pack
