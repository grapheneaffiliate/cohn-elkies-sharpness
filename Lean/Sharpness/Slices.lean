import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.ZMod.Basic

namespace Sharpness.Slices

open scoped BigOperators
open Finset
variable {n : ℕ} [NeZero n]

/-- Positive character synthesis; the forward DFT in Mathlib uses the minus sign. -/
noncomputable def plusSynth (c : ZMod n → ℂ) (y : ZMod n) : ℂ :=
  ∑ j : ZMod n, ZMod.stdAddChar (j*y) * c j

noncomputable def minusSynth (c : ZMod n → ℂ) (y : ZMod n) : ℂ :=
  ∑ j : ZMod n, ZMod.stdAddChar (-(j*y)) * c j

theorem plusDft (c : ZMod n → ℂ) (k : ZMod n) :
    ZMod.dft (plusSynth c) k = (n : ℂ) * c k := by
  have hv : plusSynth c = fun y ↦ ZMod.dft c (-y) := by
    ext y
    simp [plusSynth, ZMod.dft_apply, smul_eq_mul]
  rw [hv, ZMod.dft_comp_neg, ZMod.dft_dft]
  simp [smul_eq_mul]

theorem minusDft (c : ZMod n → ℂ) (k : ZMod n) :
    ZMod.dft (minusSynth c) k = (n : ℂ) * c (-k) := by
  have hv : minusSynth c = ZMod.dft c := by
    ext y
    simp [minusSynth, ZMod.dft_apply, smul_eq_mul]
  rw [hv, ZMod.dft_dft]
  rfl

theorem plusOrderBound (c : ZMod n → ℂ) (m : ℕ)
    (hc : ∀ j, m < addOrderOf j → c j = 0) (k : ZMod n)
    (hk : m < addOrderOf k) : ZMod.dft (plusSynth c) k = 0 := by
  rw [plusDft, hc k hk, mul_zero]

theorem minusOrderBound (c : ZMod n → ℂ) (m : ℕ)
    (hc : ∀ j, m < addOrderOf j → c j = 0) (k : ZMod n)
    (hk : m < addOrderOf k) : ZMod.dft (minusSynth c) k = 0 := by
  rw [minusDft, hc (-k) (by simpa using hk), mul_zero]

section Family

variable {T : Type*} [Fintype T]

noncomputable def aggregate (freq : T → ZMod n) (c : T → ℂ) (j : ZMod n) : ℂ :=
  ∑ i : T, if freq i=j then c i else 0

theorem groupedPlus (freq : T → ZMod n) (c : T → ℂ) (y : ZMod n) :
    plusSynth (aggregate freq c) y =
      ∑ i : T, ZMod.stdAddChar (freq i*y) * c i := by
  classical
  unfold plusSynth aggregate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite, eq_comm]

theorem groupedMinus (freq : T → ZMod n) (c : T → ℂ) (y : ZMod n) :
    minusSynth (aggregate freq c) y =
      ∑ i : T, ZMod.stdAddChar (-(freq i*y)) * c i := by
  classical
  unfold minusSynth aggregate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_ite, eq_comm]

omit [NeZero n] in
theorem aggregateOrder (freq : T → ZMod n) (c : T → ℂ) (m : ℕ)
    (hc : ∀ i, c i ≠ 0 → addOrderOf (freq i) ≤ m) (k : ZMod n)
    (hk : m < addOrderOf k) : aggregate freq c k = 0 := by
  classical
  unfold aggregate
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hf : freq i=k
  · have hz : c i = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hf ▸ hc i hn)) hk
    simp [hf,hz]
  · simp [hf]

theorem finiteFamily (freq : T → ZMod n) (c : T → ℂ) (m : ℕ)
    (hc : ∀ i, c i ≠ 0 → addOrderOf (freq i) ≤ m) (k : ZMod n)
    (hk : m < addOrderOf k) :
    ZMod.dft (fun y ↦ ∑ i : T, ZMod.stdAddChar (freq i*y)*c i) k = 0 ∧
    ZMod.dft (fun y ↦ ∑ i : T, ZMod.stdAddChar (-(freq i*y))*c i) k = 0 := by
  constructor
  · have h : (fun y ↦ ∑ i : T, ZMod.stdAddChar (freq i*y)*c i) =
        plusSynth (aggregate freq c) := by
      funext y
      exact (groupedPlus freq c y).symm
    rw [h]
    exact plusOrderBound _ m (aggregateOrder freq c m hc) k hk
  · have h : (fun y ↦ ∑ i : T, ZMod.stdAddChar (-(freq i*y))*c i) =
        minusSynth (aggregate freq c) := by
      funext y
      exact (groupedMinus freq c y).symm
    rw [h]
    exact minusOrderBound _ m (aggregateOrder freq c m hc) k hk

end Family

/-- An ordinary maximum in a finite nonempty support, not an LCM. -/
theorem ordinaryMaximum {α : Type*} [Fintype α] (f : α → ℂ) (o : α → ℕ)
    (hne : ∃ x, f x ≠ 0) :
    ∃ m, (∀ x, f x ≠ 0 → o x ≤ m) ∧ ∃ x, o x=m ∧ f x ≠ 0 := by
  classical
  let S := (Finset.univ.filter (fun x ↦ f x ≠ 0)).image o
  have mem (x : α) (hx : f x ≠ 0) : o x ∈ S :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  obtain ⟨x,hx⟩ := hne
  have hS : S.Nonempty := ⟨o x,mem x hx⟩
  refine ⟨S.max' hS, ?_, ?_⟩
  · intro y hy
    exact Finset.le_max' S (o y) (mem y hy)
  · obtain ⟨y,hy,hoy⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    exact ⟨y,hoy,(Finset.mem_filter.mp hy).2⟩

omit [NeZero n] in
theorem orderDvd (x : ZMod n) : addOrderOf x ∣ n := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  simp [nsmul_eq_mul]

section Slice

variable {I J : Type*} [Fintype I] [Fintype J]
variable (a : ZMod n → ZMod n → I → ℂ)
variable (b : ZMod n → ZMod n → J → ℂ)
variable (pA : ZMod n → I → ZMod n → J → ℂ)
variable (pB : ZMod n → J → ZMod n → I → ℂ)

/-- The partial coefficient in the inverse expansion of a, fixing x,z.
pA contains normalization and the remaining characters, independent of y and η. -/
noncomputable def coeffA (x : ZMod n) (z : I) (η : ZMod n) : ℂ :=
  ∑ ξ : ZMod n, ∑ ζ : J, pA x z ξ ζ * b ξ η ζ

/-- The partial coefficient in the forward expansion of b, fixing η,ζ.
pB contains the remaining characters, independent of x and ξ. -/
noncomputable def coeffB (η : ZMod n) (ζ : J) (x : ZMod n) : ℂ :=
  ∑ y : ZMod n, ∑ z : I, pB η ζ y z * a x y z

/-- The inverse and forward expansions are hypotheses; they are stated
explicitly so this lemma does not assume a hidden transform normalization. -/
theorem twoSlices (D E : ℕ)
    (invA : ∀ x y z, a x y z = plusSynth (coeffA b pA x z) y)
    (fwdB : ∀ ξ η ζ, b ξ η ζ = minusSynth (coeffB a pB η ζ) ξ)
    (maxA : ∀ x y z, a x y z ≠ 0 → addOrderOf x ≤ D)
    (maxB : ∀ ξ η ζ, b ξ η ζ ≠ 0 → addOrderOf η ≤ E)
    (attainA : ∃ x y z, addOrderOf x = D ∧ a x y z ≠ 0)
    (attainB : ∃ ξ η ζ, addOrderOf η = E ∧ b ξ η ζ ≠ 0) :
    (∃ x z, addOrderOf x = D ∧ (∃ y, a x y z ≠ 0) ∧
       ∀ k, E < addOrderOf k → ZMod.dft (fun y ↦ a x y z) k = 0) ∧
    (∃ η ζ, addOrderOf η = E ∧ (∃ ξ, b ξ η ζ ≠ 0) ∧
       ∀ k, D < addOrderOf k → ZMod.dft (fun ξ ↦ b ξ η ζ) k = 0) := by
  classical
  obtain ⟨x,y,z,hx,ha⟩ := attainA
  obtain ⟨ξ,η,ζ,hη,hb⟩ := attainB
  constructor
  · refine ⟨x,z,hx,⟨y,ha⟩, ?_⟩
    intro k hk
    have heq : (fun y ↦ a x y z) = plusSynth (coeffA b pA x z) := by
      funext y
      exact invA x y z
    rw [heq]
    apply plusOrderBound _ E _ k hk
    intro j hj
    unfold coeffA
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    have hz : b u j v = 0 := by
      by_contra hn
      exact (not_lt_of_ge (maxB u j v hn)) hj
    simp [hz]
  · refine ⟨η,ζ,hη,⟨ξ,hb⟩, ?_⟩
    intro k hk
    have heq : (fun ξ ↦ b ξ η ζ) = minusSynth (coeffB a pB η ζ) := by
      funext ξ
      exact fwdB ξ η ζ
    rw [heq]
    apply minusOrderBound _ D _ k hk
    intro j hj
    unfold coeffB
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    have hz : a j u v = 0 := by
      by_contra hn
      exact (not_lt_of_ge (maxA j u v hn)) hj
    simp [hz]

/-- The ordinary maxima need not be supplied: nonempty supports suffice. -/
theorem twoSlicesExist
    (invA : ∀ x y z, a x y z = plusSynth (coeffA b pA x z) y)
    (fwdB : ∀ ξ η ζ, b ξ η ζ = minusSynth (coeffB a pB η ζ) ξ)
    (nzA : ∃ x y z, a x y z ≠ 0)
    (nzB : ∃ ξ η ζ, b ξ η ζ ≠ 0) :
    ∃ D E : ℕ,
      0<D ∧ 0<E ∧ D∣n ∧ E∣n ∧
      (∀ x y z, a x y z ≠ 0 → addOrderOf x ≤ D) ∧
      (∀ ξ η ζ, b ξ η ζ ≠ 0 → addOrderOf η ≤ E) ∧
      (∃ x z, addOrderOf x = D ∧ (∃ y, a x y z ≠ 0) ∧
        ∀ k, E < addOrderOf k → ZMod.dft (fun y ↦ a x y z) k = 0) ∧
      (∃ η ζ, addOrderOf η = E ∧ (∃ ξ, b ξ η ζ ≠ 0) ∧
        ∀ k, D < addOrderOf k → ZMod.dft (fun ξ ↦ b ξ η ζ) k = 0) := by
  obtain ⟨x,y,z,h⟩ := nzA
  obtain ⟨ξ,η,ζ,h'⟩ := nzB
  obtain ⟨D,hD,⟨v,hv,hva⟩⟩ := ordinaryMaximum
    (fun p : ZMod n × ZMod n × I ↦ a p.1 p.2.1 p.2.2)
    (fun p ↦ addOrderOf p.1) ⟨(x,y,z),h⟩
  obtain ⟨E,hE,⟨w,hw,hwb⟩⟩ := ordinaryMaximum
    (fun p : ZMod n × ZMod n × J ↦ b p.1 p.2.1 p.2.2)
    (fun p ↦ addOrderOf p.2.1) ⟨(ξ,η,ζ),h'⟩
  have hDA : ∀ x y z, a x y z ≠ 0 → addOrderOf x ≤ D :=
    fun x y z hn ↦ hD (x,y,z) hn
  have hEB : ∀ ξ η ζ, b ξ η ζ ≠ 0 → addOrderOf η ≤ E :=
    fun ξ η ζ hn ↦ hE (ξ,η,ζ) hn
  obtain ⟨sA,sB⟩ := twoSlices a b pA pB D E invA fwdB hDA hEB
    ⟨v.1,v.2.1,v.2.2,hv,hva⟩ ⟨w.1,w.2.1,w.2.2,hw,hwb⟩
  have hDn : D ∣ n := by rw [← hv]; exact orderDvd v.1
  have hEn : E ∣ n := by rw [← hw]; exact orderDvd w.2.1
  exact ⟨D,E,Nat.pos_of_dvd_of_pos hDn (Nat.pos_of_ne_zero (NeZero.ne n)),
    Nat.pos_of_dvd_of_pos hEn (Nat.pos_of_ne_zero (NeZero.ne n)),hDn,hEn,hDA,hEB,sA,sB⟩

end Slice


/-- Counting-measure orthogonality, for the concrete full two-variable pair. -/
theorem charSum (t : ZMod n) :
    (∑ j : ZMod n, ZMod.stdAddChar (t*j)) = if t = 0 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

section Concrete

noncomputable def exA (x _y : ZMod 2) (_z : Unit) : ℂ := if x=0 then 1 else 0
noncomputable def exB (_ξ η : ZMod 2) (_ζ : Unit) : ℂ := if η=0 then 2 else 0
noncomputable def exPA (x : ZMod 2) (_z : Unit) (ξ : ZMod 2) (_ζ : Unit) : ℂ :=
  (1/4 : ℂ) * ZMod.stdAddChar (x*ξ)
noncomputable def exPB (η : ZMod 2) (_ζ : Unit) (y : ZMod 2) (_z : Unit) : ℂ :=
  ZMod.stdAddChar (-(η*y))

theorem exInv : ∀ x y z, exA x y z = plusSynth (coeffA exB exPA x z) y := by
  intro x y z
  have heq (j : ZMod 2) :
      coeffA exB exPA x z j = if j=0 then (if x=0 then 1 else 0) else 0 := by
    by_cases hj : j=0
    · simp [coeffA, exB, exPA, hj, mul_comm _ (2:ℂ), mul_left_comm _ (2:ℂ),
        ← Finset.mul_sum, charSum]
      split <;> norm_num
    · simp [coeffA, exB, hj]
  simp [exA, plusSynth, heq, mul_ite]

theorem exFwd : ∀ ξ η ζ, exB ξ η ζ = minusSynth (coeffB exA exPB η ζ) ξ := by
  intro ξ η ζ
  have heq (j : ZMod 2) :
      coeffB exA exPB η ζ j = if j=0 then (if η=0 then 2 else 0) else 0 := by
    by_cases hj : j=0
    · simp [coeffB, exA, exPB, hj, ← neg_mul, charSum]
    · simp [coeffB, exA, hj]
  simp [exB, minusSynth, heq, mul_ite]

theorem exMaxA : ∀ x y z, exA x y z ≠ 0 → addOrderOf x ≤ 1 := by
  intro x y z h
  have hx : x=0 := by
    by_contra hn
    exact h (by simp [exA,hn])
  simp [hx]

theorem exMaxB : ∀ ξ η ζ, exB ξ η ζ ≠ 0 → addOrderOf η ≤ 1 := by
  intro ξ η ζ h
  have hx : η=0 := by
    by_contra hn
    exact h (by simp [exB,hn])
  simp [hx]

theorem exAttainA : ∃ x y z, addOrderOf x = 1 ∧ exA x y z ≠ 0 :=
  ⟨0,0,(),by simp,by simp [exA]⟩

theorem exAttainB : ∃ ξ η ζ, addOrderOf η = 1 ∧ exB ξ η ζ ≠ 0 :=
  ⟨0,0,(),by simp,by norm_num [exB]⟩

theorem concrete :
    (∃ x z, addOrderOf x = 1 ∧ (∃ y, exA x y z ≠ 0) ∧
       ∀ k, 1 < addOrderOf k → ZMod.dft (fun y ↦ exA x y z) k = 0) ∧
    (∃ η ζ, addOrderOf η = 1 ∧ (∃ ξ, exB ξ η ζ ≠ 0) ∧
       ∀ k, 1 < addOrderOf k → ZMod.dft (fun ξ ↦ exB ξ η ζ) k = 0) :=
  twoSlices exA exB exPA exPB 1 1 exInv exFwd exMaxA exMaxB exAttainA exAttainB

/-- With n=2 and support at a unit, changing the bound to one is invalid. -/
noncomputable def badCoef (j : ZMod 2) : ℂ := if j=1 then 1 else 0

theorem negativeControl : ZMod.dft (plusSynth badCoef) (1 : ZMod 2) ≠ 0 := by
  rw [plusDft]
  norm_num [badCoef]

theorem witnessValue : ZMod.dft (plusSynth badCoef) (1 : ZMod 2) = 2 := by
  rw [plusDft]
  norm_num [badCoef]

end Concrete

#print axioms orderDvd
#print axioms ordinaryMaximum
#print axioms twoSlicesExist
#print axioms groupedPlus
#print axioms groupedMinus
#print axioms aggregateOrder
#print axioms finiteFamily
#print axioms charSum
#print axioms exInv
#print axioms exFwd
#print axioms exMaxA
#print axioms exMaxB
#print axioms exAttainA
#print axioms exAttainB
#print axioms concrete
#print axioms negativeControl
#print axioms witnessValue

#print axioms plusDft
#print axioms minusDft
#print axioms plusOrderBound
#print axioms minusOrderBound
#print axioms twoSlices

end Sharpness.Slices
