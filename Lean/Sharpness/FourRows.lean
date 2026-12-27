import Sharpness.FirstIdentity
import Sharpness.ModularTests

/-!
# Classify the finite value and slope equations

X and Y are the two value lists. P contains the sums of the slopes.
The third row tests differences of monomials, so its constant term
vanishes. No slope at the origin is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.JetRank
open Finset

def FourRows (k l : ℕ) (X Y P : Vector) : Prop :=
  (∀ b c, 4*b+6*c=k → sample l (X-Y) 0 b c = 0) ∧
  (∀ b c, 4*b+6*c=k → firstD k l P Y b c = 0) ∧
  (∀ b c a d, 4*b+6*c=k+2 → 4*a+6*d=k+2 →
    (∑ i ∈ range (l+1), (modularCoeff b c i - modularCoeff a d i) * P i) = 0) ∧
  (∀ b c, 4*b+6*c+2=k → secondD k l P Y b c +
    (((k:ℂ)-1)*((k:ℂ)-2)/24) * sample l (X-Y) 1 b c = 0)

theorem ignores_origin (P : Vector) (z : ℂ) :
    timesIndex (Function.update P 0 z) = timesIndex P := by
  funext n
  by_cases h : n = 0
  · simp [h, timesIndex]
  · simp [timesIndex, Function.update_of_ne h]

theorem reduce_four {k l : ℕ} (hk : 0 < k) (hm : k%4=0) (hl : l ≤ k/12+1)
    {X Y P : Vector} (h : FourRows k l X Y P) :
    (∀ i < l, X i = Y i) ∧ ∃ z : ℂ, Summation k l (Function.update P 0 z) Y := by
  obtain ⟨hX,hD,hP,hA⟩ := h
  have he := first_identity k l hm hl (X-Y) hX
  obtain ⟨z, hz, _⟩ := adjust_zero k l hk hm P hP
  refine ⟨fun i hi => sub_eq_zero.mp (he i hi),z,hz,?_,?_⟩
  · intro b c hw
    rw [firstD, ignores_origin]
    exact hD b c hw
  · intro b c hw
    have hsub : sample l (X-Y) 1 b c = 0 :=
      sum_eq_zero fun i hi => mul_eq_zero_of_right _ (he i (mem_range.mp hi))
    specialize hA b c hw
    rw [hsub, mul_zero, add_zero] at hA
    rw [secondD, ignores_origin]
    exact hA

theorem restore_four {k l : ℕ} {P Y : Vector}
    (h : Summation k l P Y) : FourRows k l Y Y P := by
  refine ⟨?_,h.2.1,?_,?_⟩
  · intro b c _
    simp [sample]
  · intro b c a d hb ha
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr ((h.1 b c hb).trans (h.1 a d ha).symm)
  · intro b c hw
    simp [h.2.2 b c hw, sample]

def Compatible (d : ℕ) : Prop :=
  ∃ X Y P : Vector, Y 0 = 1 ∧ FourRows (d/2) (d/24+1) X Y P

theorem compatible_iff (d : ℕ) (hd : 0 < d) (hm : 8 ∣ d) :
    Compatible d ↔ d=8 ∨ d=24 := by
  have hk : 0 < d/2 := by omega
  have h4 : (d/2)%4 = 0 := by omega
  have hdiv : d/2/12 = d/24 := by omega
  have e := summation_iff (d/2) hk h4
  rw [hdiv] at e
  constructor
  · rintro ⟨X,Y,P,hY,h⟩
    obtain ⟨_,z,hs⟩ := reduce_four hk h4 (by omega) h
    have h' := e.mp ⟨_,Y,hY,hs⟩
    omega
  · intro h
    obtain ⟨P,Y,hY,hs⟩ := e.mpr (by omega)
    exact ⟨Y,Y,P,hY,restore_four hs⟩

theorem compatible8 : Compatible 8 :=
  ⟨h4,h4,p4,rfl,restore_four witness_eight⟩

theorem compatible24 : Compatible 24 :=
  ⟨h12,h12,p12,rfl,restore_four witness_twenty_four⟩

theorem incompatible16 : ¬ Compatible 16 := by
  rw [compatible_iff 16 (by decide) (by decide)]
  decide

#print axioms ignores_origin
#print axioms reduce_four
#print axioms restore_four
#print axioms compatible_iff
#print axioms compatible8
#print axioms compatible24
#print axioms incompatible16

end Sharpness.JetRank
