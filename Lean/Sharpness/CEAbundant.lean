import Sharpness.CEAnnuli

/-! A superlinear lower bound for the number of persistent distances. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Sharpness.Packing

variable {d : ℕ} {r : ℝ}

/-- Using n² disjoint annuli forces at least n³ distinct persistent lengths
within radius 13 r n². -/
theorem persistent_cubic (hd : 2 ≤ d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1) (n : ℕ) :
    ∃ A : Finset ℝ, n^3 ≤ A.card ∧
      ∀ a ∈ A, a ≤ 13*r*(n:ℝ)^2 ∧ r ≤ a ∧ ∃ v : Space d, ‖v‖ = a ∧ Persistent r v := by
  classical
  let t (i : ℕ) := r*(n:ℝ)^2 + 12*r*i + 6*r
  have ht (i : ℕ) : 5*r < t i := by
    unfold t
    linarith only [hr,show 0 ≤ r*(n:ℝ)^2 by positivity,show 0 ≤ 12*r*i by positivity]
  choose A hA h using fun i => annulus_persistent hd hr hl he (ht i)
  have hcount (i : ℕ) : n ≤ (A i).card := by
    have hle : r * (n:ℝ)^2 ≤ r * ((A i).card:ℝ)^2 :=
      le_trans (by unfold t; linarith only [hr,show 0 ≤ 12*r*i by positivity]) (hA i)
    have hsq := (mul_le_mul_iff_right₀ hr).mp hle
    exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (show (2:ℕ) ≠ 0 by decide)).mp hsq
  have hdis (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro a hi hj
    have hu := (abs_le.mp (h i a hi).1).2
    have hv := (abs_le.mp (h j a hj).1).1
    have hstep : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    unfold t at hu hv
    linarith only [hu,hv,hr,mul_le_mul_of_nonneg_left hstep hr.le]
  have hpair : (Finset.range (n^2) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with hi | hi
    · exact hdis i j hi
    · exact (hdis j i hi).symm
  refine ⟨(Finset.range (n^2)).biUnion A,?_,?_⟩
  · rw [Finset.card_biUnion hpair]
    calc
      n^3 = ∑ _i ∈ Finset.range (n^2), n := by simp [pow_succ]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcount i
  intro a ha
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨hb,hp⟩ := h i a hx
  refine ⟨?_,hp⟩
  have hstep : (i:ℝ)+1 ≤ (n:ℝ)^2 := by exact_mod_cast Finset.mem_range.mp hi
  unfold t at hb
  linarith only [(abs_le.mp hb).2,hr,mul_le_mul_of_nonneg_left hstep hr.le]

#print axioms persistent_cubic
end Sharpness.Packing
