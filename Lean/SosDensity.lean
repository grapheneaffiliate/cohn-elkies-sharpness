import SosWave

/-! The three-point comparison for arbitrary separated sets. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

open HalfMass MeasureTheory Filter Metric Finset

theorem local_bound {ι : Type} (s : Finset ι) (a : ι) (ha : a ∈ s)
    (f : ι → ℝ) (K : ι → ι → ℝ)
    (hp : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, K i j)
    (hc : ∀ i ∈ s, i ≠ a → f i + (K a i + (K i a + K i i)) ≤ 0)
    (hd : ∀ i ∈ s, i ≠ a → ∀ j ∈ s, j ≠ a → i ≠ j → K i j ≤ 0) :
    ∑ i ∈ s, f i ≤ f a + K a a := by
  classical
  let t := s.erase a
  have h₁ (i : ι) (hi : i ∈ t) : ∑ j ∈ t, K i j ≤ K i i := by
    calc
      _ ≤ ∑ j ∈ t, if i = j then K i i else 0 := by
        refine sum_le_sum fun j hj => ?_
        split
        · next h => rw [h]
        · exact hd i (mem_erase.mp hi).2 (mem_erase.mp hi).1 j
            (mem_erase.mp hj).2 (mem_erase.mp hj).1 (by assumption)
      _ = _ := by simp [hi]
  have h₂ : ∑ i ∈ t, f i + (∑ i ∈ t, K a i) +
      ∑ i ∈ t, ∑ j ∈ s, K i j ≤ 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_nonpos
    intro i hi
    rw [← add_sum_erase _ (K i) ha]
    linarith only [h₁ i hi, hc i (mem_erase.mp hi).2 (mem_erase.mp hi).1]
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ (K a) ha] at hp
  rw [← add_sum_erase _ f ha]
  unfold t at h₂
  linarith only [hp,h₂]

theorem density_energy (hd : 0 < d) {r R : ℝ} (hR : 0 < R) {f : 𝓢(Space d, ℂ)}
    (hf : Feasible f R) {A : ℝ} (ha : 0 < A)
    (hE : ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
      ∑ x ∈ s, ∑ y ∈ s, (f (x-y)).re ≤ s.card * A) :
    density d r ≤ ENNReal.ofReal (A / (𝓕 f 0).re) := by
  refine iSup_le fun S => iSup_le fun hs => ?_
  apply window_limit d R hR S _ (div_pos ha hf.pos)
  intro ε hε
  have hb := bulk d hd R hf (ε * (𝓕 f 0).re) (mul_pos hε hf.pos)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop (T-R)] with L hL
  intro s hsub
  have hsep : Separated r (s : Set (Space d)) :=
    fun _ hx _ hy hn => hs (hsub hx).1 (hsub hy).1 hn
  have h := deficit_algebra _ _ _ _ _ _ _ _ ha hf.pos
    (positive_energy hf s (ball 0 (L+R)) measurableSet_ball measure_ball_lt_top.ne _)
    (cross_window hf L s (fun _ hx => (hsub hx).2)) (hT (L+R) (by linarith))
  apply le_of_mul_le_mul_left _ ha
  rw [mul_comm A (s.card:ℝ)]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr (hE s hsep))).trans h

#print axioms local_bound
#print axioms density_energy
end Sharpness.Packing.CdLS
