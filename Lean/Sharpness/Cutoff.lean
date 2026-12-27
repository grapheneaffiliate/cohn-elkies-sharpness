import Sharpness.Why

/-!
# The exact cutoff is forced

Padding both lists by zeros embeds a shorter test into the full test.
At weight 12 the short case has full rank. The final proof isolates the
two conflicting scalar equations in dimension sixteen without using rank.
-/
set_option autoImplicit false
namespace Sharpness.JetRank
open Finset

private theorem pad_sum (n m : ℕ) (h : n ≤ m) (X Y : Vector) :
    (∑ i ∈ range m, Y i * (if i < n then X i else 0)) =
    ∑ i ∈ range n, Y i * X i := by
  rw [← sum_subset (s₁ := range n) (range_mono h) (f := fun i =>
    Y i * (if i < n then X i else 0)) (by
    intro i _ hi
    simp [show ¬ i < n by simpa using hi])]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]

theorem pad {l s k : ℕ} (hl : l ≤ s) {P H : Vector}
    (h : Single disc k l P H) :
    Single disc k s (fun i => if i < l+1 then P i else 0)
      (fun i => if i < l then H i else 0) := by
  intro n a b c ha hw
  specialize h n a b c ha hw
  unfold pairing at *
  rw [pad_sum (l+1) (s+1) (by omega) P (fun i =>
    column disc n [⟨1,a,b,c⟩] (2*i)),
    pad_sum l s hl H (fun i => column disc n [⟨1,a,b,c⟩] (2*i+1))]
  exact h

theorem exact_cutoff (k l : ℕ) (hk : 0 < k) (hm : k%4=0)
    (hl : 0 < l) (hu : l ≤ k/12+1) :
    (∃ X Y P : Vector, Y 0 = 1 ∧ FourRows k l X Y P) ↔
      (k=4 ∧ l=1) ∨ (k=12 ∧ l=2) := by
  constructor
  · rintro ⟨X,Y,P,hY,h⟩
    obtain ⟨_,z,hz⟩ := reduce_four hk hm hu h
    have hs := (summation_iff_single _ _ (by omega) _ _).mp hz
    have hh := (normalized_iff k hk hm).mp
      ⟨_,_,by simpa [hl] using hY,pad hu hs⟩
    rcases hh with rfl | rfl
    · omega
    by_cases h1 : l = 1
    · subst l
      exact (rootful_impossible disc _ _ hY (from_single _ _ _ _ _ hs)).elim
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact compatible8
    · exact compatible24

theorem conflict16 {X Y P : Vector} (h0 : Y 0 = 1)
    (same : X 0 = Y 0)
    (e4sq : firstD 8 1 P Y 2 0 = 0)
    (e6row : secondD 8 1 P Y 0 1 +
      (7*6/24) * sample 1 (X-Y) 1 0 1 = 0) : False := by
  have a : (mono 0 2 0 0).1 = 1 := by decide +kernel
  have b : (mono 0 2 0 1).1 = 480 := by decide +kernel
  have c : (mono 0 0 1 1).1 = -504 := by decide +kernel
  norm_num [firstD, secondD, sample, sum_range_succ, timesIndex, qcoef,
    same, h0, a, b, c] at e4sq e6row
  norm_num [e6row] at e4sq

theorem dimension_and_cutoff (d l : ℕ) (hd : 0 < d) (hl : 0 < l)
    (hu : l ≤ d/24+1) :
    ((∃ u v, ThetaPhase.Orbit d u v) ∧
      ∃ X Y P : Vector, Y 0 = 1 ∧ FourRows (d/2) l X Y P) ↔
      (d=8 ∧ l=1) ∨ (d=24 ∧ l=2) := by
  rw [ThetaPhase.orbit_iff]
  by_cases hm : 8 ∣ d
  · rw [exact_cutoff (d/2) l (by omega) (by omega) hl (by omega)]
    omega
  · omega

#print axioms dimension_and_cutoff
#print axioms pad
#print axioms exact_cutoff
#print axioms conflict16

end Sharpness.JetRank
