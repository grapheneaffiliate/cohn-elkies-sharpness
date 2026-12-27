import Sharpness.RamProduct
import Sharpness.RamInfinite

/-! From ordinary modular summation identities to the two coefficient lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Sharpness.JetRank
open Finset

def qcoef (a b c n : ℕ) : ℂ := ((mono a b c n).1 : ℂ)

def sample (r : ℕ) (X : Vector) (a b c : ℕ) : ℂ :=
  ∑ n ∈ range r, qcoef a b c n * X n

def timesIndex (X : Vector) : Vector := fun i => i * X i

def jetTest (l : ℕ) (P H : Vector) (a b c : ℕ) : ℂ :=
  sample (l+1) P a b c + 6*a * sample l H (a-1) b c

theorem jetTest_eq (l : ℕ) (P H : Vector) (a b c : ℕ) :
    pairing l P H (column disc 0 [⟨1,a,b,c⟩]) = jetTest l P H a b c := by
  have he (i : ℕ) : column disc 0 [⟨1,a,b,c⟩] (2*i) = qcoef a b c i := by
    simp [column, lift, read, qcoef, mono, show 2*i/2 = i by omega]
  have ho (i : ℕ) : column disc 0 [⟨1,a,b,c⟩] (2*i+1) = (a:ℂ)*qcoef (a-1) b c i := by
    rw [column, lift, read, ite_eq_right (by omega), show (2*i+1)/2 = i by omega]
    simp [qcoef, mono, combine, term]
  simp only [pairing, he, ho, jetTest, sample, mul_assoc, ← Finset.mul_sum]

theorem qcoef_eq (a b c n : ℕ) :
    qcoef a b c n = ((PowerSeries.coeff n (mon a b c) : ℤ) : ℂ) := by
  have h : project false (mono a b c) = mon a b c := project_mono false a b c
  rw [← h, project_coeff]
  rfl

theorem index_identity (r : ℕ) (X : Vector) (a b c : ℕ) :
    12 * sample r (timesIndex X) a b c =
    ((a:ℂ)+4*b+6*c) * sample r X (a+1) b c - a * sample r X (a-1) (b+1) c -
    4*b * sample r X a (b-1) (c+1) - 6*c * sample r X a (b+2) (c-1) := by
  simp only [sample, timesIndex, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have ht := congrArg (fun t : ℤ => (t : ℂ)) (ram_product n
    (fun i _ => (ramAll i).1) (fun i _ => (ramAll i).2.1)
    (fun i _ => (ramAll i).2.2) a b c n le_rfl)
  push_cast at ht
  simp only [qcoef_eq]
  linear_combination X n * ht

def firstD (k l : ℕ) (P H : Vector) (b c : ℕ) : ℂ :=
  2 * sample (l+1) (timesIndex P) 0 b c + k * sample l H 0 b c

def secondD (k l : ℕ) (P H : Vector) (b c : ℕ) : ℂ :=
  sample (l+1) (timesIndex (timesIndex P)) 0 b c +
    ((k:ℂ)-1) * sample l (timesIndex H) 0 b c

def Summation (k l : ℕ) (P H : Vector) : Prop :=
  (∀ b c, 4*b+6*c = k+2 → sample (l+1) P 0 b c = 0) ∧
  (∀ b c, 4*b+6*c = k → firstD k l P H b c = 0) ∧
  (∀ b c, 4*b+6*c+2 = k → secondD k l P H b c = 0)

theorem d1_relation {l : ℕ} (k : ℕ) (P H : Vector)
    (b c : ℕ) (hw : 4*b + 6*c = k) :
    6 * firstD k l P H b c =
      k * jetTest l P H 1 b c -
      4*b * sample (l+1) P 0 (b-1) (c+1) -
      6*c * sample (l+1) P 0 (b+2) (c-1) := by
  subst k
  have h := index_identity (l+1) P 0 b c
  simp only [firstD, jetTest, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_mul, Nat.zero_add, Nat.reduceSub] at *
  linear_combination h

theorem d2_relation {l : ℕ} (k : ℕ) (P H : Vector)
    (b c : ℕ) (hw : 4*b + 6*c + 2 = k) :
    144 * secondD k l P H b c =
      ((k:ℂ)-2) * (((k:ℂ)-1) * jetTest l P H 2 b c -
        sample (l+1) P 0 (b+1) c -
        4*b * jetTest l P H 1 (b-1) (c+1) - 6*c * jetTest l P H 1 (b+2) (c-1)) -
      6 * (4*b * firstD k l P H (b-1) (c+1) + 6*c * firstD k l P H (b+2) (c-1)) := by
  subst k
  have hp := index_identity (l+1) (timesIndex P) 0 b c
  have hh := index_identity l H 0 b c
  have hq := index_identity (l+1) P 1 b c
  simp only [firstD, secondD, jetTest, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_mul, Nat.zero_add, Nat.reduceSub] at *
  linear_combination 12 * hp + (4*(b:ℂ)+6*c) * hq + 12*((4*(b:ℂ)+6*c)+1) * hh

private theorem neighbors {w b c : ℕ} {f : ℕ → ℕ → ℂ}
    (hw : 4*b+6*c+2 = w) (h : ∀ i j, 4*i+6*j = w → f i j = 0) :
    4*(b:ℂ) * f (b-1) (c+1) = 0 ∧ 6*(c:ℂ) * f (b+2) (c-1) = 0 := by
  constructor
  · by_cases hb : b = 0
    · simp [hb]
    · rw [h _ _ (by omega), mul_zero]
  · by_cases hc : c = 0
    · simp [hc]
    · rw [h _ _ (by omega), mul_zero]

theorem d1_iff {k l : ℕ} (hk : 4 ≤ k) (P H : Vector)
    (h0 : ∀ b c, 4*b+6*c = k+2 → sample (l+1) P 0 b c = 0)
    (b c : ℕ) (hw : 4*b + 6*c = k) :
    firstD k l P H b c = 0 ↔ jetTest l P H 1 b c = 0 := by
  obtain ⟨u,v⟩ := neighbors (w:=k+2) (b:=b) (c:=c) (f:=sample (l+1) P 0) (by omega) h0
  have h := d1_relation (l:=l) k P H b c hw
  rw [u, v, sub_zero, sub_zero] at h
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa [mul_eq_zero, hn] using (show 6 * firstD k l P H b c = 0 ↔
    k * jetTest l P H 1 b c = 0 by rw [h])

theorem d2_iff {k l : ℕ} (hk : 4 ≤ k) (P H : Vector)
    (h0 : ∀ b c, 4*b+6*c = k+2 → sample (l+1) P 0 b c = 0)
    (h1 : ∀ b c, 4*b+6*c = k → firstD k l P H b c = 0)
    (b c : ℕ) (hw : 4*b + 6*c + 2 = k) :
    secondD k l P H b c = 0 ↔ jetTest l P H 2 b c = 0 := by
  have hj (i j : ℕ) (hij : 4*i+6*j=k) : jetTest l P H 1 i j = 0 :=
    (d1_iff hk P H h0 i j hij).mp (h1 i j hij)
  obtain ⟨u,v⟩ := neighbors (f:=jetTest l P H 1) hw hj
  obtain ⟨x,y⟩ := neighbors (f:=firstD k l P H) hw h1
  have h := d2_relation (l:=l) k P H b c hw
  rw [u,v,x,y,h0 (b+1) c (by omega),sub_zero,sub_zero,sub_zero,
    add_zero,mul_zero,sub_zero] at h
  have hn : (k:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  have hm : (k:ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 2 by omega))
  simpa [mul_eq_zero, hn, hm] using (show 144 * secondD k l P H b c = 0 ↔
    ((k:ℂ)-2) * (((k:ℂ)-1) * jetTest l P H 2 b c) = 0 by rw [h])

/-- No condition on the size of P or H, and no assumption on shifted tests. -/
theorem summation_iff_single (k l : ℕ) (hk : 4 ≤ k) (P H : Vector) :
    Summation k l P H ↔ Single disc k l P H := by
  rw [← unshifted_iff_single]
  simp only [jetTest_eq]
  constructor
  · rintro ⟨h0,h1,h2⟩ a b c ha hw
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
    · simpa [jetTest] using h0 b c (by omega)
    · exact (d1_iff hk P H h0 b c (by omega)).mp (h1 b c (by omega))
    · exact (d2_iff hk P H h0 h1 b c (by omega)).mp (h2 b c (by omega))
  · intro j
    have h0 (b c : ℕ) (hw : 4*b+6*c=k+2) : sample (l+1) P 0 b c = 0 := by
      simpa [jetTest] using j 0 b c (by decide) (by omega)
    have h1 (b c : ℕ) (hw : 4*b+6*c=k) : firstD k l P H b c = 0 :=
      (d1_iff hk P H h0 b c hw).mpr (j 1 b c (by decide) (by omega))
    exact ⟨h0,h1,fun b c hw =>
      (d2_iff hk P H h0 h1 b c hw).mpr (j 2 b c (by decide) (by omega))⟩

theorem summation_iff (k : ℕ) (hk : 0 < k) (hm : k%4=0) :
    (∃ P H : Vector, H 0 = 1 ∧ Summation k (k/12+1) P H) ↔ k = 4 ∨ k = 12 := by
  simp only [summation_iff_single k _ (by omega), normalized_iff k hk hm]

theorem witness_eight : Summation 4 1 p4 h4 :=
  (summation_iff_single 4 1 (by decide) p4 h4).mpr witness4

theorem witness_twenty_four : Summation 12 2 p12 h12 :=
  (summation_iff_single 12 2 (by decide) p12 h12).mpr witness12

theorem no_sixteen : ¬ ∃ P H : Vector, H 0 = 1 ∧ Summation 8 1 P H :=
  fun h => (by decide : ¬ (8 = 4 ∨ 8 = 12)) ((summation_iff 8
    (by decide) (by decide)).mp h)

#print axioms jetTest_eq
#print axioms qcoef_eq
#print axioms index_identity
#print axioms d1_relation
#print axioms d2_relation
#print axioms d1_iff
#print axioms d2_iff
#print axioms summation_iff_single
#print axioms summation_iff
#print axioms witness_eight
#print axioms witness_twenty_four
#print axioms no_sixteen

end Sharpness.JetRank
