import Sharpness.ExLeech

/-!
# A binary code of length 24 for the Leech construction

The first twelve bits are free. The last twelve are the indicated parity
checks. These rows come from putting the shifts of the mask 101011100011
with the final parity bit into systematic form over the binary field.
The proofs verify the displayed rows directly.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Sharpness.Packing.Leech
namespace Golay

def rows : Fin 12 → Fin 7 → Fin 12 :=
  ![![0, 2, 5, 8, 9, 10, 11],
    ![0, 1, 2, 3, 5, 6, 8],
    ![1, 2, 3, 4, 6, 7, 9],
    ![2, 3, 4, 5, 7, 8, 10],
    ![3, 4, 5, 6, 8, 9, 11],
    ![0, 2, 4, 6, 7, 8, 11],
    ![0, 1, 2, 3, 7, 10, 11],
    ![0, 1, 3, 4, 5, 9, 10],
    ![1, 2, 4, 5, 6, 10, 11],
    ![0, 3, 6, 7, 8, 9, 10],
    ![1, 4, 7, 8, 9, 10, 11],
    ![0, 1, 5, 6, 7, 9, 11]]

def syndrome : Word →+ (Fin 12 → ZMod 2) where
  toFun w j := (w (Fin.natAdd 12 j) : ZMod 2) -
    ((∑ i, w (Fin.castAdd 12 (rows j i)) : ℤ) : ZMod 2)
  map_zero' := by ext; simp
  map_add' u v := by
    funext j
    simp only [Pi.add_apply,Int.cast_add,Finset.sum_add_distrib]
    abel

theorem syndrome_onto : Function.Surjective syndrome := by
  intro v
  refine ⟨Fin.addCases (m := 12) (n := 12) (motive := fun _ => ℤ)
    (fun _ => 0) (fun j => (v j).val),?_⟩
  funext j
  simp only [syndrome,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Fin.addCases_left,Fin.addCases_right]
  simp

def C : AddSubgroup Word := syndrome.ker

theorem index : C.index = 4096 := by
  rw [C,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr syndrome_onto]
  simp [Nat.card_eq_fintype_card,ZMod.card]

theorem mem_iff (w : Word) :
    w ∈ C ↔ ∀ j : Fin 12, w (Fin.natAdd 12 j) % 2 =
      (∑ i, w (Fin.castAdd 12 (rows j i)) % 2) % 2 := by
  have hmod (t : ℤ) : ((t % 2 : ℤ) : ZMod 2) = (t : ZMod 2) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.mod_modEq _ _)
  rw [C,AddMonoidHom.mem_ker,funext_iff]
  refine forall_congr' fun j => ?_
  change (w (Fin.natAdd 12 j) : ZMod 2) -
    ((∑ i, w (Fin.castAdd 12 (rows j i)) : ℤ) : ZMod 2) = 0 ↔ _
  rw [sub_eq_zero]
  have hh : ((∑ i, w (Fin.castAdd 12 (rows j i)) % 2 : ℤ) : ZMod 2) =
      ((∑ i, w (Fin.castAdd 12 (rows j i)) : ℤ) : ZMod 2) := by
    simp only [Int.cast_sum,hmod]
  rw [← hh,ZMod.intCast_eq_intCast_iff]
  rfl

theorem ones : (fun _ => (1:ℤ)) ∈ C := by
  rw [mem_iff]
  intro j
  norm_num

theorem even (w : Word) (hw : ∀ i, w i % 2 = 0) : w ∈ C := by
  rw [mem_iff]
  simp [hw]

def weight (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool) : ℕ :=
    b0.toNat+b1.toNat+b2.toNat+b3.toNat+b4.toNat+b5.toNat+b6.toNat+b7.toNat+b8.toNat+b9.toNat+b10.toNat+b11.toNat
    + ((b0.toNat+b2.toNat+b5.toNat+b8.toNat+b9.toNat+b10.toNat+b11.toNat) % 2)
    + ((b0.toNat+b1.toNat+b2.toNat+b3.toNat+b5.toNat+b6.toNat+b8.toNat) % 2)
    + ((b1.toNat+b2.toNat+b3.toNat+b4.toNat+b6.toNat+b7.toNat+b9.toNat) % 2)
    + ((b2.toNat+b3.toNat+b4.toNat+b5.toNat+b7.toNat+b8.toNat+b10.toNat) % 2)
    + ((b3.toNat+b4.toNat+b5.toNat+b6.toNat+b8.toNat+b9.toNat+b11.toNat) % 2)
    + ((b0.toNat+b2.toNat+b4.toNat+b6.toNat+b7.toNat+b8.toNat+b11.toNat) % 2)
    + ((b0.toNat+b1.toNat+b2.toNat+b3.toNat+b7.toNat+b10.toNat+b11.toNat) % 2)
    + ((b0.toNat+b1.toNat+b3.toNat+b4.toNat+b5.toNat+b9.toNat+b10.toNat) % 2)
    + ((b1.toNat+b2.toNat+b4.toNat+b5.toNat+b6.toNat+b10.toNat+b11.toNat) % 2)
    + ((b0.toNat+b3.toNat+b6.toNat+b7.toNat+b8.toNat+b9.toNat+b10.toNat) % 2)
    + ((b1.toNat+b4.toNat+b7.toNat+b8.toNat+b9.toNat+b10.toNat+b11.toNat) % 2)
    + ((b0.toNat+b1.toNat+b5.toNat+b6.toNat+b7.toNat+b9.toNat+b11.toNat) % 2)

def permitted (n : ℕ) : Bool :=
  n == 0 || n == 8 || n == 12 || n == 16 || n == 24

theorem weight_test : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool, permitted (weight b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11) = true := by
  decide +kernel

#print axioms weight_test

private theorem sum7 (f : Fin 7 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

private theorem sum12 (f : Fin 12 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

def binaryWt (x : Fin 12 → Bool) : ℕ :=
  (∑ i, (x i).toNat) + ∑ j, (∑ i, (x (rows j i)).toNat) % 2

theorem binary_permitted (x : Fin 12 → Bool) : permitted (binaryWt x) = true := by
  have he : binaryWt x = weight (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) := by
    simp only [binaryWt,sum12,sum7,weight,add_assoc]
    rfl
  rw [he]
  exact weight_test (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11)

def bit (m : ℤ) : Bool := decide (m % 2 = 1)

theorem bit_eq (m : ℤ) : ((bit m).toNat : ℤ) = m%2 := by
  rcases Int.emod_two_eq_zero_or_one m with h|h <;> simp [bit,h]

theorem weight_eq {w : Word} (hw : w ∈ C) :
    wt w = (binaryWt (fun i => bit (w (Fin.castAdd 12 i))) : ℤ) := by
  rw [wt,Fin.sum_univ_add (a := 12) (b := 12),binaryWt]
  simp only [Nat.cast_add,Nat.cast_sum,Int.natCast_emod,Nat.cast_ofNat,bit_eq,
    (mem_iff w).mp hw]

theorem weight_values {w : Word} (hw : w ∈ C) :
    wt w = 0 ∨ wt w = 8 ∨ wt w = 12 ∨ wt w = 16 ∨ wt w = 24 := by
  rw [weight_eq hw]
  have h := binary_permitted (fun i => bit (w (Fin.castAdd 12 i)))
  simp only [permitted,Bool.or_eq_true,beq_iff_eq] at h
  omega

theorem code : Code C where
  ones := ones
  even := even
  doubly w hw := by have := weight_values hw; omega
  minimum w hw := by have := weight_values hw; omega

theorem exists_code : ∃ C : AddSubgroup Word, Code C ∧ C.index = 4096 :=
  ⟨C,code,index⟩

#print axioms index
#print axioms binary_permitted
#print axioms weight_values
#print axioms code
#print axioms exists_code

end Golay
end Sharpness.Packing.Leech
