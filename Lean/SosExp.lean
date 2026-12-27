import SosTaylor

/-! A rational majorant for exp(-x) on the linking interval. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS
variable {A E : ℤ} {x : ℝ}

def expOk (A E : ℤ) : Bool :=
  (0 < E) && ((Nat.factorial 180:ℤ) * S^181 ≤ E * (tay id A 180).1)

theorem cast_tay (a : ℤ) (n : ℕ) :
    iR (tay id a n).1 = (tay iR (iR a) n).1 ∧
    iR (tay id a n).2 = (tay iR (iR a) n).2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [tay,id_eq,iR,Int.cast_add,Int.cast_mul] at ih ⊢
    simp only [ih.1,ih.2,and_self]

theorem exp_ok (h : expOk A E = true) (ha : 0 ≤ iR A) :
    iR S * Real.exp (-(iR A/iR S)) ≤ iR E := by
  simp only [expOk,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : 0 < iR E := by unfold iR;exact_mod_cast h.1
  have hs := scale_pos
  have hT := T_right (n:=180) (by decide) (div_nonneg ha hs.le)
  have hp : iR ((Nat.factorial 180:ℤ) * S^181) ≤ iR (E * (tay id A 180).1) := by
    unfold iR
    exact_mod_cast h.2
  have hm (a b : ℤ) : iR (a*b) = iR a * iR b := Int.cast_mul _ _
  have hc (n : ℕ) : iR (S^n) = iR S ^ n := Int.cast_pow _ _
  rw [hm,hc,hm,(cast_tay _ _).1, (tay_real _ _).1,pow_succ _ 180] at hp
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hnat (n : ℕ) : iR n = (n:ℝ) := Int.cast_natCast _
  rw [hnat] at hp
  have hr : 0 < ((Nat.factorial 180):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hr (pow_pos hs 180))
  calc
    _ = (Nat.factorial 180) * (iR S ^ 180 * iR S) := by ring
    _ ≤ _ := hp
    _ ≤ iR E * (iR S ^ 180 * ((Nat.factorial 180) * Real.exp (iR A / iR S))) := by gcongr
    _ = _ := by ring

def den : ℤ := ((Nat.factorial 48):ℤ) * S^49
theorem den_pos : 0 < iR den := by
  have hs := scale_pos
  have hf : 0 < ((Nat.factorial 48):ℝ) := by positivity
  unfold den iR at *
  push_cast
  positivity

theorem near_exp (h : expOk A E = true) (ha : 0 ≤ iR A) (hx : iR A ≤ iR S * x) :
    iR den * Real.exp (-x) ≤ iR E * (tay iR (iR A - iR S*x) 48).1 := by
  let a := iR A / iR S
  have hs := scale_pos
  have hl : a - x ≤ 0 := sub_nonpos.mpr ((div_le_iff₀' hs).mpr hx)
  have hT := T_left (n:=48) (by decide) hl
  have hp := exp_ok h ha
  have he : 0 < iR E := (mul_pos hs (Real.exp_pos _)).trans_le hp
  have hd : iR den = (Nat.factorial 48) * iR S ^ 49 := by unfold iR den;push_cast;rfl
  have hb : (iR A - iR S * x)/iR S = a-x := by
    rw [sub_div,mul_div_cancel_left₀ _ hs.ne']
  rw [hd,(tay_real _ _).1,hb]
  calc
    _ = (iR S * Real.exp (-a)) * (iR S ^ 48 * ((Nat.factorial 48) * Real.exp (a-x))) := by
      rw [pow_succ _ 48,show -x = -a+(a-x) by ring,Real.exp_add]
      ring
    _ ≤ _ := by gcongr

#print axioms exp_ok
#print axioms near_exp
end Sharpness.Packing.CdLS
