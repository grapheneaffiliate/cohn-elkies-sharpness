import Sharpness.ExLeech

/-! The minimum of the scaled dimension 24 lattice. -/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing.Leech
variable {C : AddSubgroup Word}

/-- Reduction to the two possible parities from the usual construction. -/
theorem raw_parity (hC : Code C) (z : Word) :
    z ∈ raw C ↔ ∃ (b : ℤ) (w : Word), (b = 0 ∨ b = 1) ∧ w ∈ C ∧
      (∀ i, z i = b + 2*w i) ∧ 8 ∣ (∑ i, z i) - 4*b := by
  constructor
  · rintro ⟨k,w,hw,hz,hs⟩
    refine ⟨k%2,w + (fun _ => k/2),Int.emod_two_eq_zero_or_one _,C.add_mem hw (const_mem hC _),?_,?_⟩
    · intro i
      rw [Pi.add_apply,hz]
      omega
    · simp only [hz,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
      omega
  · rintro ⟨b,w,_,hw,hz,hs⟩
    refine ⟨b,w,hw,hz,?_⟩
    simp only [hz,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    norm_num at hs
    omega

private theorem even_residue (m : ℤ) (hm : m%2 = 0) : 8 ∣ m^2 - 2*m := by
  obtain ⟨a,rfl⟩ := Int.dvd_iff_emod_eq_zero.mpr hm
  rcases Int.emod_two_eq_zero_or_one a with h|h
  · obtain ⟨b,rfl⟩ := Int.dvd_iff_emod_eq_zero.mpr h
    exact ⟨2*b^2-b,by ring⟩
  · obtain ⟨b,rfl⟩ := Int.odd_iff.mpr h
    exact ⟨2*b^2+b,by ring⟩

private theorem even_min (hC : Code C) {w : Word} (hw : w ∈ C)
    (hs : 4 ∣ ∑ i, w i) (hp : 0 < energy w) : 8 ≤ energy w := by
  rcases hC.minimum w hw with h0|h8
  · have hall : ∀ i, w i % 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => Int.emod_nonneg (w j) (by decide : (2:ℤ) ≠ 0))).mp h0 i
        (Finset.mem_univ _)
    have hdiv : 8 ∣ energy w - 2*(∑ i, w i) := by
      rw [energy,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => even_residue _ (hall i)
    omega
  · exact h8.trans (wt_le_energy w)

theorem raw_minimum (hC : Code C) {z : Word} (hz : z ∈ raw C) (hne : z ≠ 0) :
    32 ≤ energy z := by
  obtain ⟨b,w,hb,hw,he,hs⟩ := (raw_parity hC z).mp hz
  rcases hb with rfl|rfl
  · have hm : energy z = 4*energy w := by
      rw [energy,energy,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
    have hpos := energy_pos hne
    have hwpos : 0 < energy w := by omega
    have hs' : 4 ∣ ∑ i, w i := by
      simp only [he,zero_add,← Finset.mul_sum] at hs
      omega
    have := even_min hC hw hs' hwpos
    omega
  · have hodd : 24 ≤ energy z := by
      calc
        (24:ℤ) = ∑ _i : Fin 24, (1:ℤ) := by simp
        _ ≤ energy z := by
          refine Finset.sum_le_sum ?_
          intro i _
          have hne' : z i ≠ 0 := by rw [he]; omega
          exact Int.add_one_le_of_lt (sq_pos_of_ne_zero hne')
    have := raw_even hC hz
    omega

theorem normalized_even (hC : Code C) {x : Space 24} (hx : x ∈ normalized C) :
    ∃ n : ℕ, ‖x‖^2 = 2*n := by
  obtain ⟨z,hz,rfl⟩ := mem_normalized.mp hx
  obtain ⟨a,ha⟩ := raw_even hC hz
  have hnonneg : 0 ≤ energy z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ a := by omega
  refine ⟨a.toNat,?_⟩
  rw [embed_sq,ha,← Int.cast_natCast,Int.toNat_of_nonneg hp]
  push_cast
  ring

theorem normalized_minimum (hC : Code C) {x : Space 24}
    (hx : x ∈ normalized C) (h : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨z,hz,rfl⟩ := mem_normalized.mp hx
  have hne : z ≠ 0 := by rintro rfl; exact h (map_zero _)
  have he : (32:ℝ) ≤ energy z := by exact_mod_cast raw_minimum hC hz hne
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)).mp
  rw [embed_sq]
  linarith

theorem normalized_separated (hC : Code C) :
    Separated 2 (normalized C : Set (Space 24)) := by
  intro x hx y hy hn
  rw [dist_eq_norm]
  exact normalized_minimum hC ((normalized C).sub_mem hx hy) (sub_ne_zero.mpr hn)

theorem normalized_integral (hC : Code C) : IntegralHull (normalized C) := by
  intro x hx y hy
  obtain ⟨a,ha⟩ := normalized_even hC hx
  obtain ⟨b,hb⟩ := normalized_even hC hy
  obtain ⟨m,hm⟩ := normalized_even hC ((normalized C).sub_mem hx hy)
  refine ⟨(a:ℤ)+b-m,?_⟩
  push_cast
  rw [norm_sub_sq_real] at hm
  linarith only [hm,ha,hb]

#print axioms embed_sq
#print axioms raw_even
#print axioms raw_parity
#print axioms raw_minimum
#print axioms normalized_even
#print axioms normalized_minimum
#print axioms normalized_separated
#print axioms normalized_integral

/-- The vector 4(e₀ − e₁) attains the minimum after scaling. -/
theorem normalized_exact (hC : Code C) : ∃ x ∈ normalized C, ‖x‖ = 2 := by
  let w : Word := fun i => (if i=0 then 2 else 0) - (if i=1 then 2 else 0)
  let z : Word := fun i => 2*w i
  have hw : w ∈ C := by
    apply hC.even
    intro i
    unfold w
    split_ifs <;> norm_num
  have hz : z ∈ raw C := by
    refine ⟨0,w,hw,by simp [z],?_⟩
    simp [w,Finset.sum_sub_distrib]
  have he : energy z = 32 := by
    have hterm (i : Fin 24) : z i ^ 2 =
        (if i=0 then (16:ℤ) else 0) + (if i=1 then (16:ℤ) else 0) := by
      by_cases hi : i = 0
      · subst i
        norm_num [z,w]
      · by_cases hj : i = 1 <;> norm_num [z,w,hi,hj]
    simp [energy,hterm,Finset.sum_add_distrib]
  refine ⟨embed z,mem_normalized.mpr ⟨z,hz,rfl⟩,?_⟩
  have hsq := embed_sq z
  rw [he] at hsq
  norm_num at hsq
  nlinarith [norm_nonneg (embed z)]

theorem certificate (hC : Code C) [DiscreteTopology (normalized C)] [IsZLattice ℝ (normalized C)]
    (hv : ZLattice.covolume (normalized C) MeasureTheory.volume = 1) :
    EvenCertificate 24 2 :=
  ⟨normalized C,inferInstance,inferInstance,normalized_integral hC,hv,
   fun _ hx => normalized_even hC hx,normalized_separated hC⟩

#print axioms normalized_exact
#print axioms certificate

end Sharpness.Packing.Leech
