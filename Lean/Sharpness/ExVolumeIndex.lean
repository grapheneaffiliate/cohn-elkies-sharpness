import Sharpness.ExLeech
/-!
# Index of the integral Leech coordinates

The intersection of the raw subgroup and twice the code subgroup has
index two in each. Thus the parity extension exactly cancels the extra
sum constraint.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Sharpness.Packing.Leech

variable {C : AddSubgroup Word}

private def twice : Word →+ Word where
  toFun w := fun i => 2*w i
  map_zero' := by ext; simp
  map_add' u v := by ext; simp [mul_add]

private lemma twice_apply (w : Word) (i : Fin 24) : twice w i = 2*w i := rfl

private theorem twice_inj : Function.Injective twice := by
  intro w v he
  ext i
  have h := congrFun he i
  rw [twice_apply, twice_apply] at h
  omega

private theorem twice_index : twice.range.index = 2^24 := by
  have he : twice.range = AddSubgroup.pi Set.univ
      (fun _ : Fin 24 => AddSubgroup.zmultiples (2:ℤ)) := by
    ext w
    rw [AddSubgroup.mem_pi]
    constructor
    · rintro ⟨v,rfl⟩ i _
      exact Int.mem_zmultiples_iff.mpr ⟨v i,rfl⟩
    · intro h
      choose v hv using fun i => Int.mem_zmultiples_iff.mp (h i (Set.mem_univ i))
      exact ⟨v,funext (fun i => (hv i).symm)⟩
  rw [he, AddSubgroup.index_pi]
  simp [Int.index_zmultiples]

private def e : Word := Pi.single 0 2

private theorem e_sum : ∑ i, e i = 2 := by simp [e,Pi.single_apply]

private theorem e_mem (hc : Code C) : e ∈ C := by
  apply hc.even
  intro i
  simp only [e, Pi.single_apply]
  split <;> norm_num

private theorem code_sum_even (hc : Code C) {w : Word} (hw : w ∈ C) :
    2 ∣ ∑ i, w i := by
  have h : 2 ∣ (∑ i, w i) - wt w := by
    rw [wt, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => by omega
  have ht := hc.doubly w hw
  omega

private theorem raw_double_iff {w : Word} (hw : w ∈ C) :
    twice w ∈ raw C ↔ 4 ∣ ∑ i, w i := by
  constructor
  · rintro ⟨k,v,_,h,hk⟩
    have hsum : 2*(∑ i, w i) = 24*k + 2*(∑ i, v i) := by
      have h' : (∑ i, 2*w i) = ∑ i, (k+2*v i) := Finset.sum_congr rfl (fun i _ => h i)
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
      norm_num at h'
      exact h'
    have h0 := h 0
    rw [twice_apply] at h0
    omega
  · intro hh
    exact ⟨0,w,hw,by simp [twice_apply],by simpa using hh⟩

private theorem raw_rel_twice (hc : Code C) : (raw C).relIndex (C.map twice) = 2 := by
  have hm : twice e ∈ C.map twice := ⟨e,e_mem hc,rfl⟩
  have hne : (raw C).relIndex (C.map twice) ≠ 1 := by
    intro h
    have := (raw_double_iff (e_mem hc)).mp (AddSubgroup.relIndex_eq_one.mp h hm)
    rw [e_sum] at this
    omega
  have hd : (raw C).relIndex (C.map twice) ∣ 2 := by
    refine AddSubgroup.relIndex_dvd_two_iff.mpr ⟨twice e,hm,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [← map_add,raw_double_iff (C.add_mem hw (e_mem hc)),raw_double_iff hw]
    simp only [Pi.add_apply, Finset.sum_add_distrib, e_sum]
    have := code_sum_even hc hw
    omega
  exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hne

private theorem twice_rel_raw (hc : Code C) : (C.map twice).relIndex (raw C) = 2 := by
  let a : Word := fun i => 1 + 2 * e i
  have hm : a ∈ raw C := ⟨1,e,e_mem hc,fun _ => rfl,by rw [e_sum];norm_num⟩
  have hne : (C.map twice).relIndex (raw C) ≠ 1 := by
    intro h
    obtain ⟨w,_,hw⟩ := AddSubgroup.relIndex_eq_one.mp h hm
    have he : 2*w 0 = 1+2*e 0 := congrFun hw 0
    omega
  have hd : (C.map twice).relIndex (raw C) ∣ 2 := by
    refine AddSubgroup.relIndex_dvd_two_iff.mpr ⟨a,hm,?_⟩
    rintro z ⟨k,w,hw,hz,_⟩
    by_cases hk : k%2 = 0
    · right
      refine ⟨w + (fun _ => k/2),C.add_mem hw (const_mem hc _),?_⟩
      ext i
      simp only [twice_apply, Pi.add_apply, hz]
      omega
    · left
      refine ⟨w + e + (fun _ => k/2+1),C.add_mem (C.add_mem hw (e_mem hc)) (const_mem hc _),?_⟩
      ext i
      simp only [twice_apply, Pi.add_apply, a, hz]
      omega
  exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hne

theorem raw_index (hc : Code C) : (raw C).index = C.index * 2^24 := by
  have h := congrArg AddSubgroup.index (inf_comm (C.map twice) (raw C))
  rw [AddSubgroup.index_inf, AddSubgroup.index_inf, twice_rel_raw hc, raw_rel_twice hc,
      AddSubgroup.index_map_of_injective _ twice_inj, twice_index] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

#print axioms raw_index
end Sharpness.Packing.Leech
