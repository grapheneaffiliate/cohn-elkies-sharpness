import Sharpness.CEFiniteLattice

/-!
# The integer conditions for the dimension 24 lattice

The subgroup C is the inverse image in integer coordinates of a binary
linear code. Only its weight restrictions and the constant and even
vectors are used for the norm and separation calculations.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing.Leech

abbrev Word := Fin 24 → ℤ

def wt (w : Word) : ℤ := ∑ i, w i % 2

structure Code (C : AddSubgroup Word) : Prop where
  ones : (fun _ => (1 : ℤ)) ∈ C
  even : ∀ w : Word, (∀ i, w i % 2 = 0) → w ∈ C
  doubly : ∀ w ∈ C, 4 ∣ wt w
  minimum : ∀ w ∈ C, wt w = 0 ∨ 8 ≤ wt w

/-- Keeping the parity parameter as an integer makes the subgroup laws linear. -/
def raw (C : AddSubgroup Word) : AddSubgroup Word where
  carrier := {z | ∃ (k : ℤ) (w : Word), w ∈ C ∧ (∀ i, z i = k + 2*w i) ∧
    4 ∣ (∑ i, w i) - 2*k}
  zero_mem' := ⟨0,0,C.zero_mem,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨a,u,hu,hx,ha⟩ ⟨b,v,hv,hy,hb⟩
    refine ⟨a+b,u+v,C.add_mem hu hv,?_,?_⟩
    · intro i
      simp only [Pi.add_apply,hx,hy]
      ring
    · simp only [Pi.add_apply,Finset.sum_add_distrib]
      omega
  neg_mem' := by
    rintro x ⟨a,u,hu,hx,ha⟩
    refine ⟨-a,-u,C.neg_mem hu,?_,?_⟩
    · intro i
      simp only [Pi.neg_apply,hx]
      ring
    · simp only [Pi.neg_apply,Finset.sum_neg_distrib]
      omega

def embed : Word →+ Space 24 where
  toFun z := WithLp.toLp 2 (fun i => (z i : ℝ) / Real.sqrt 8)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_div]

def normalized (C : AddSubgroup Word) : Submodule ℤ (Space 24) :=
  AddSubgroup.toIntSubmodule ((raw C).map embed)

@[simp] theorem embed_apply (z : Word) (i : Fin 24) :
    embed z i = (z i : ℝ) / Real.sqrt 8 := rfl

theorem mem_normalized {C : AddSubgroup Word} {x : Space 24} :
    x ∈ normalized C ↔ ∃ z ∈ raw C, embed z = x := Iff.rfl

def energy (z : Word) : ℤ := ∑ i, z i ^ 2

theorem embed_sq (z : Word) : ‖embed z‖^2 = (energy z : ℝ) / 8 := by
  rw [EuclideanSpace.norm_sq_eq,energy,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs,sq_abs,embed_apply,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),
    Int.cast_pow]

private theorem residue_sq (m : ℤ) : 4 ∣ m^2 - m%2 := by
  rcases Int.emod_two_eq_zero_or_one m with h|h
  · obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr h
    rw [h,ha]
    exact ⟨a^2,by ring⟩
  · obtain ⟨a,ha⟩ := Int.odd_iff.mpr h
    rw [h,ha]
    exact ⟨a^2+a,by ring⟩

theorem energy_mod (w : Word) : 4 ∣ energy w - wt w := by
  rw [energy,wt,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => residue_sq _

theorem energy_pos {z : Word} (h : z ≠ 0) : 0 < energy z := by
  have hx : ∃ i, z i ≠ 0 := by
    by_contra! hzero
    exact h (funext hzero)
  obtain ⟨i,hi⟩ := hx
  exact Finset.sum_pos' (fun j _ => sq_nonneg (z j)) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem wt_le_energy (w : Word) : wt w ≤ energy w := by
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases h : w i = 0
  · simp [h]
  · have hp := sq_pos_of_ne_zero h
    omega

variable {C : AddSubgroup Word}

theorem const_mem (hC : Code C) (k : ℤ) : (fun _ => k) ∈ C := by
  simpa [Pi.smul_def,zsmul_eq_mul] using C.zsmul_mem hC.ones k

theorem raw_even (hC : Code C) {z : Word} (hz : z ∈ raw C) : 16 ∣ energy z := by
  obtain ⟨k,w,hw,hz,ha⟩ := hz
  have he : energy z = 24*k^2 + 4*k*(∑ i, w i) + 4*energy w := by
    simp only [energy,hz,show ∀ a : ℤ, (k+2*a)^2 = k^2 + 4*k*a + 4*a^2 by intro; ring,
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num
  obtain ⟨b,hb⟩ := ha
  have hd : 4 ∣ energy w := by
    have hm := energy_mod w
    have hd := hC.doubly w hw
    omega
  obtain ⟨a,ha⟩ := hd
  refine ⟨2*k^2 + k*b + a,?_⟩
  rw [he,ha,show (∑ i, w i) = 4*b + 2*k by omega]
  ring

#print axioms embed_sq
#print axioms raw_even

end Sharpness.Packing.Leech
