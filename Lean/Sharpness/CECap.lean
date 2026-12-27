import Sharpness.CEPhase

/-! A translate-independent bound on local occupancy of separated sets. -/
set_option autoImplicit false
open Metric
namespace Sharpness.Packing

theorem window_cap {d : ℕ} {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Space d, ∀ s : Finset (Space d),
      Separated r (s : Set (Space d)) → (∀ x ∈ s, x ∈ ball z R) → (s.card : ℝ) ≤ K := by
  classical
  obtain ⟨t,_,ht,hcover⟩ := (isCompact_closedBall (0 : Space d) R).finite_cover_balls
    (half_pos hr)
  let _ := ht.fintype
  refine ⟨(Fintype.card t : ℝ)+1,by positivity,?_⟩
  intro z s hs hb
  have h (x : s) : ∃ y : t, dist ((x : Space d)-z) (y : Space d) < r/2 := by
    have hx : (x : Space d)-z ∈ closedBall (0 : Space d) R := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (mem_ball.mp (hb x x.property)).le
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨⟨y,hy⟩,mem_ball.mp hxy⟩
  choose a ha using h
  have hinj : Function.Injective a := by
    intro x y heq
    apply Subtype.ext
    by_contra hne
    have hsep := hs x.property y.property hne
    have hxy := dist_triangle_right ((x : Space d)-z) ((y : Space d)-z) (a y : Space d)
    rw [dist_sub_right] at hxy
    have hx := ha x
    rw [heq] at hx
    linarith only [hsep,hxy,hx,ha y]
  have hcard : s.card ≤ Fintype.card t := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective a hinj
  exact (Nat.cast_le.mpr hcard).trans (le_add_of_nonneg_right zero_le_one)

#print axioms window_cap
end Sharpness.Packing
