import Sharpness.MirrorShape
import Sharpness.MirrorTable

/-! The center-line coefficient at the slightly enlarged radius. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Mellin.Mirror
open Finset Real

def cap (k : ℕ) (x : ℝ) : ℝ := stripFactor k x * stripFactor k (2+x)
theorem cap_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < cap k x :=
  mul_pos (stripFactor_pos _ hx) (stripFactor_pos _ (by positivity))

theorem allBelow_get {n r p q i : ℕ} (hn : n ≤ i) (hr : i < n+r)
    (ht : allBelow p q n r) : number i p q := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [allBelow] at ht
    rcases hn.eq_or_lt with rfl|hl
    · exact ht.1
    · exact ih (n:=n+1) (by omega) (by omega) ht.2

private theorem rising_real (a b k : ℕ) :
    (rising a b k : ℝ) = ∏ j ∈ range k, ((a:ℝ)+b*j) := by
  induction k with
  | zero => simp [rising]
  | succ k ih => rw [rising, prod_range_succ, Nat.cast_mul, ih];push_cast;rfl

private theorem rising_scale {k : ℕ} (hk : 0 < k) (a b : ℕ) (hb : 0 < b) :
    (rising (a*k) b k : ℝ) = ((b:ℝ)*k)^k * stripFactor k ((a:ℝ)/b) := by
  rw [rising_real,show ((b:ℝ)*k)^k = ∏ _ ∈ range k, ((b:ℝ)*k) by simp,stripFactor,
      ← prod_mul_distrib]
  refine prod_congr rfl (fun j _ => ?_)
  push_cast
  field_simp

private theorem pair_scale {k : ℕ} (hk : 0 < k) (u : ℕ) :
    (pair u k : ℝ) = ((2*(k:ℝ))^k)^2 * cap k (u/2) := by
  rw [pair,Nat.cast_mul,rising_scale hk _ _ (by decide),rising_scale hk _ _ (by decide)]
  push_cast
  rw [show ((u:ℝ)+4)/2 = 2+u/2 by ring,cap]
  ring

private theorem compare {C D K P Q L U V F B : ℝ} {k : ℕ}
    (hd : 0 < D) (hk : 0 < K) (hq : 0 < Q) (hl : 0 < L)
    (hb : 0 ≤ B) (hB : B ≤ C/(D*K))
    (hh : (100*Q*(L*U))^2 * C^k < (373*P*(L*V))^2 * D^k * (K^k*F)) :
    B^k * U^2 < F * ((373/100 : ℝ)*(P/Q)*V)^2 := by
  have reduced : (100*Q*U)^2 * C^k < (373*P*V)^2 * D^k * (K^k*F) := by
    apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hl)).mp
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hB k) (sq_nonneg U)).trans_lt ?_
  rw [div_pow,mul_pow D]
  field_simp
  linarith only [reduced]

def Scale (k : ℕ) (B A : ℝ) : Prop :=
  B^k * cap k (3/2)^2 < stripFactor k 4 * ((373/100 : ℝ)*A*cap k (1/2))^2

theorem scale_of_check {n k p q : ℕ} (hk : 0 < k) (he : k = 4*n)
    (hq : 0 < q) (h : number n p q)
    {R : ℝ} (hr : R^2 = 2*((n/3+1:ℕ):ℝ)*(10001/10000)) :
    Scale k (π*R^2/k) ((p:ℝ)/q) := by
  unfold number at h
  rw [← he] at h
  have H := Nat.cast_lt (α:=ℝ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pair_scale hk,
    rising_scale hk 4 1 (by decide), Nat.cast_one,one_mul,div_one] at H
  unfold Scale
  refine compare (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) ?_ H
  rw [hr]
  have hp : π ≤ 3927/1250 := by linarith [pi_lt_d4]
  have hs : (0:ℝ) ≤ ((n/3+1:ℕ):ℝ) := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp hs]

theorem data {n : ℕ} (hl : 5 ≤ n) (hu : n ≤ 124) (hs : n ≠ 6) (ht : n ≠ 9)
    {R : ℝ} (hr : R^2 = 2*((n/3+1:ℕ):ℝ)*(10001/10000)) :
    ∃ A : ℝ, 0 < A ∧ Shape (4*n) A ∧ Scale (4*n) (π*R^2/(4*n:ℕ)) A := by
  have h0 : 0 < 4*n := by omega
  rcases eq_or_ne n 5 with rfl|h5
  · refine ⟨41/50,by norm_num,shape_five,?_⟩
    simpa only [Nat.cast_ofNat] using scale_of_check h0 rfl (by decide) table₁ hr
  by_cases h12 : 12 ≤ n
  · have h : number n 11 2 := allBelow_get h12 (by omega) table₄
    refine ⟨11/2,by norm_num,shape_twelve (by omega),?_⟩
    simpa only [Nat.cast_ofNat] using scale_of_check h0 rfl (by decide) h hr
  have h : number n 3 1 := by
    by_cases h9 : n < 9
    · exact allBelow_get (by omega) (by omega) table₂
    · exact allBelow_get (by omega) (by omega) table₃
  refine ⟨3,by norm_num,shape_seven (by omega),?_⟩
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using scale_of_check h0 rfl (by decide) h hr

#print axioms scale_of_check
#print axioms data
end Sharpness.Mellin.Mirror
