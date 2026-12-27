import Sharpness.LiTarget

/-!
# A binary extended Hamming code as a finite LP certificate

Label the coordinates by distinct binary vectors. The parity and label
checks discard at most n+1 dimensions. Every nonzero word has even weight
and cannot have weight two. The real Fourier coefficients of the indicator
of any binary subgroup are nonnegative by translation of the sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Real
noncomputable section
namespace Sharpness.Packing.Li
namespace Binary

abbrev Bit := ZMod 2
abbrev Word (d : ℕ) := Fin d → Bit
variable {d n : ℕ}

private theorem cases_bit (a : Bit) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : Bit, a = 0 ∨ a = 1) a

private def sign (a : Bit) : ℝ := if a = 0 then 1 else -1

private theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases cases_bit a with rfl|rfl <;> rcases cases_bit b with rfl|rfl <;>
    simp only [zero_add,add_zero,show (1:Bit)+1=0 by decide] <;>
    norm_num [sign,show (1:Bit)≠0 by decide]

private theorem sign_nat (t : ℕ) : (-1:ℝ)^t = sign (t:Bit) := by
  induction t with
  | zero => simp [sign]
  | succ t ih =>
    rw [pow_succ,ih,Nat.cast_succ,sign_add]
    norm_num [sign,show (1:Bit)≠0 by decide]

section
variable (C : AddSubgroup (Word d))

def point (z : C) (j : Fin d) : ℤ := ((z.val j).val:ℤ)

private def pairing (k : Fin d → Fin 2) (z : C) : Bit :=
  ∑ j, ((k j).val:Bit) * z.val j

private theorem pair_add (k : Fin d → Fin 2) (u v : C) :
    pairing C k (u+v) = pairing C k u + pairing C k v := by
  simp [pairing,mul_add,Finset.sum_add_distrib]

private theorem cos_point (k : Fin d → Fin 2) (z : C) :
    Real.cos (angle 2 k (point C z)) = sign (pairing C k z) := by
  let t := ∑ j, (k j).val * (z.val j).val
  have ha : angle 2 k (point C z) = (t:ℝ)*π := by
    unfold angle point t
    push_cast
    ring
  have ht : (t:Bit) = pairing C k z := by
    simp only [t,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,pairing]
  rw [ha,Real.cos_nat_mul_pi,sign_nat,ht]

theorem frequencies [Fintype C] (k : Fin d → Fin 2) :
    0 ≤ ∑ z : C, Real.cos (angle 2 k (point C z)) := by
  simp_rw [cos_point]
  by_cases h : ∀ z : C, pairing C k z = 0
  · exact Finset.sum_nonneg fun z _ => by simp [h,sign]
  push Not at h
  obtain ⟨v,hv⟩ := h
  have he := Equiv.sum_comp (Equiv.addRight v) (fun z : C => sign (pairing C k z))
  have hs : sign (pairing C k v) = -1 := by simp [sign,hv]
  simp only [Equiv.coe_addRight,pair_add,sign_add,hs,mul_neg_one,Finset.sum_neg_distrib] at he
  linarith only [he]
end

def check (l : Fin d ↪ Word n) : Word d →+ Bit × Word n where
  toFun z := (∑ j, z j, ∑ j, z j • l j)
  map_zero' := by simp
  map_add' z y := by
    simp [add_smul,Finset.sum_add_distrib]

def code (l : Fin d ↪ Word n) : AddSubgroup (Word d) := (check l).ker

theorem size (l : Fin d ↪ Word n) :
    2^d ≤ 2^(n+1) * Nat.card (code l) := by
  have hI : (code l).index ≤ 2^(n+1) := by
    rw [code,AddSubgroup.index_ker]
    refine (Nat.card_le_card_of_injective (Subtype.val : (check l).range → Bit × Word n)
      Subtype.val_injective).trans_eq ?_
    simp [Word,Bit,Nat.card_eq_fintype_card,ZMod.card,pow_succ,mul_comm]
  calc
    _ = Nat.card (Word d) := by simp [Word,Bit,Nat.card_eq_fintype_card,ZMod.card]
    _ = _ := (code l).index_mul_card.symm
    _ ≤ _ := Nat.mul_le_mul_right _ hI

private theorem support_nonempty (z : Word d) (hz : z ≠ 0) :
    0 < (Finset.univ.filter (fun i => z i ≠ 0)).card := by
  apply Finset.card_pos.mpr
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩

theorem weight (l : Fin d ↪ Word n) (z : Word d) (hc : z ∈ code l) (hz : z ≠ 0) :
    4 ≤ (Finset.univ.filter (fun i => z i ≠ 0)).card := by
  let s := Finset.univ.filter (fun i => z i ≠ 0)
  have h : (∑ j, z j, ∑ j, z j • l j) = (0,0) := hc
  have hcard : (s.card:Bit) = 0 := by
    calc
      _ = ∑ j ∈ s, (1:Bit) := by simp
      _ = ∑ j, z j := by
        unfold s
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        rcases cases_bit (z i) with he|he <;> simp [he]
      _ = _ := (Prod.mk.inj h).1
  have he : 2 ∣ s.card := (ZMod.natCast_eq_zero_iff _ 2).mp hcard
  have ht : s.card ≠ 2 := by
    intro h2
    obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp h2
    have hs : (∑ t ∈ s, l t) = 0 := by
      calc
        _ = ∑ t, z t • l t := by
          unfold s
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro t _
          rcases cases_bit (z t) with he'|he' <;> simp [he']
        _ = _ := (Prod.mk.inj h).2
    rw [hij',Finset.sum_pair hij] at hs
    have hj : l j + l j = 0 := by
      funext a
      exact (by decide : ∀ x : Bit, x+x=0) (l j a)
    exact hij (l.injective (add_right_cancel (hs.trans hj.symm)))
  have hp : 0 < s.card := support_nonempty z hz
  change 4 ≤ s.card
  omega

theorem certificate (l : Fin d ↪ Word n) [Fintype (code l)] :
    Certificate 2 4 (point (code l)) (fun _ => 1) 0 := by
  refine ⟨by decide,by decide,?_,?_,fun _ => zero_le_one,?_,?_,?_⟩
  · ext j
    simp [point]
  · have hs : Real.sqrt (↑(4:ℕ) : ℝ) = 2 := by
      norm_num
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num),Real.sqrt_nonneg (4:ℝ)]
    rw [hs]
    norm_num
  · intro z i
    have h := (z.val i).val_lt
    unfold point
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · intro z hz
    have h := weight l z.val z.property (fun e => hz (Subtype.ext e))
    have he : (∑ j, (point (code l) z j)^2) =
        ((Finset.univ.filter (fun i => z.val i ≠ 0)).card:ℤ) := by
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro j _
      rcases cases_bit (z.val j) with h'|h' <;>
        simp only [point,h',ZMod.val_zero,ZMod.val_one] <;> norm_num
    rw [he]
    exact_mod_cast h
  · intro k
    simpa using frequencies (code l) k

theorem lp_bound (hd : d ≤ 2^n) : 1 / (2:ℝ)^(n+1) ≤ LP d 2 := by
  classical
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card (Word n) by
      simpa [Word,Bit,ZMod.card] using hd)
  let _ := Fintype.ofFinite (code l)
  refine le_trans ?_ (finite_lower (certificate l))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  have h := size l
  rw [Nat.card_eq_fintype_card] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast h

end Binary

private theorem enough_labels {k : ℕ} (hk : 8 ≤ k) : 2*k ≤ 2^(k-4) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [show k+1-4 = k-4+1 by omega,pow_succ]
    omega

/-- For every even d ≥ 16 a binary code already has a factor of at least
eight to spare at separation √2. -/
theorem sqrt_two_lower {d : ℕ} (hd : 16 ≤ d) (he : Even d) :
    8 ≤ LP d (Real.sqrt 2) := by
  obtain ⟨k,hk⟩ := he
  rw [← two_mul] at hk
  subst d
  have hl := Binary.lp_bound (enough_labels (show 8 ≤ k by omega))
  rw [lp_scale _ 2 _ (by norm_num) (by positivity),pow_mul,div_pow,
    Real.sq_sqrt (by norm_num),show (2:ℝ)^2/2 = 2 by norm_num]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [← mul_div_assoc,mul_one,eq_div_iff (by positivity),
    show (8:ℝ) = 2^3 by norm_num,← pow_add,show 3+(k-4+1) = k by omega]

theorem sixteen_lower : 8 ≤ LP 16 (Real.sqrt 2) :=
  sqrt_two_lower le_rfl (by decide)

theorem sixteen_strict : 1 < LP 16 (radius 16) := by
  rw [show radius 16 = Real.sqrt 2 by norm_num [radius]]
  exact lt_of_lt_of_le (by norm_num) sixteen_lower

#print axioms Binary.frequencies
#print axioms Binary.size
#print axioms Binary.weight
#print axioms Binary.certificate
#print axioms Binary.lp_bound
#print axioms sqrt_two_lower
#print axioms sixteen_lower
#print axioms sixteen_strict
end Sharpness.Packing.Li
