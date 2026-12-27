import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-dimensional odd and half-integral shells

Use doubled coordinates on the half-integral side. The unscaled
Hadamard matrix carries the odd-sum integer vectors onto the odd
coordinate vectors whose sum is divisible by four. Negating the
first coordinate gives a second copy with sum two modulo four.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Sharpness.ThetaFour

abbrev Z4 := Fin 4 → ℤ

def sq (x : Z4) : ℤ := ∑ i, x i ^ 2

def had (x : Z4) : Z4 :=
  ![x 0 + x 1 + x 2 + x 3,
    x 0 + x 1 - x 2 - x 3,
    x 0 - x 1 + x 2 - x 3,
    x 0 - x 1 - x 2 + x 3]

def flip (x : Z4) : Z4 := ![-x 0, x 1, x 2, x 3]

theorem had_sq (x : Z4) : sq (had x) = 4 * sq x := by
  simp [sq,Fin.sum_univ_four,had]
  ring

theorem had_had (x : Z4) (i : Fin 4) : had (had x) i = 4 * x i := by
  fin_cases i <;> simp [had] <;> ring

theorem had_injective : Function.Injective had := by
  intro x y h
  funext i
  have := had_had x i
  rw [h,had_had] at this
  omega

theorem flip_sq (x : Z4) : sq (flip x) = sq x := by
  simp [sq,Fin.sum_univ_four,flip]

theorem flip_flip (x : Z4) : flip (flip x) = x := by
  funext i
  fin_cases i <;> simp [flip]

private theorem flip_odd {x : Z4} (hx : ∀ i, Odd (x i)) (i : Fin 4) :
    Odd (flip x i) := by
  fin_cases i <;> simp [flip,hx]

theorem had_odd {x : Z4} (hx : Odd (∑ i, x i)) (i : Fin 4) :
    Odd (had x i) := by
  rw [Int.odd_iff,Fin.sum_univ_four] at hx
  rw [Int.odd_iff]
  fin_cases i <;> simp [had] <;> omega

theorem had_sum (x : Z4) : ∑ i, had x i = 4 * x 0 := by
  simpa [had,Fin.sum_univ_four] using had_had x 0

theorem had_image {y : Z4} (hy : ∀ i, Odd (y i)) (hs : 4 ∣ ∑ i, y i) :
    ∃ x : Z4, Odd (∑ i, x i) ∧ had x = y := by
  have h0 := Int.odd_iff.mp (hy 0)
  have h1 := Int.odd_iff.mp (hy 1)
  have h2 := Int.odd_iff.mp (hy 2)
  have h3 := Int.odd_iff.mp (hy 3)
  rw [Fin.sum_univ_four] at hs
  let x : Z4 := fun i => had y i / 4
  have hx (i : Fin 4) : had y i = 4 * x i := by
    unfold x
    fin_cases i <;> simp [had] <;> omega
  have he : had x = y := by
    apply had_injective
    funext i
    rw [had_had,hx]
  refine ⟨x,?_,he⟩
  rw [Fin.sum_univ_four]
  change Odd (had x 0)
  rw [he]
  exact hy 0

/-- The Boolean chooses which of the two residue classes is produced. -/
def doubled (x : Z4) (b : Bool) : Z4 := if b then flip (had x) else had x

theorem doubled_sq (x : Z4) (b : Bool) : sq (doubled x b) = 4 * sq x := by
  cases b <;> simp [doubled,flip_sq,had_sq]

theorem doubled_odd {x : Z4} (hx : Odd (∑ i, x i)) (b : Bool) (i : Fin 4) :
    Odd (doubled x b i) := by
  cases b
  · exact had_odd hx i
  · exact flip_odd (had_odd hx) i

theorem doubled_class {x : Z4} (hx : Odd (∑ i, x i)) (b : Bool) :
    (∑ i, doubled x b i) % 4 = if b then 2 else 0 := by
  rw [Int.odd_iff,Fin.sum_univ_four] at hx
  cases b <;> simp [doubled,had,flip,Fin.sum_univ_four] <;> omega

theorem doubled_injective {x y : Z4} {b c : Bool}
    (hx : Odd (∑ i, x i)) (hy : Odd (∑ i, y i)) (h : doubled x b = doubled y c) :
    x = y ∧ b = c := by
  have hb := doubled_class hx b
  rw [h,doubled_class hy] at hb
  have hc : b = c := by cases b <;> cases c <;> simp_all only [Bool.false_eq_true,
    ↓reduceIte, Bool.true_eq_false] <;> norm_num at *
  subst c
  refine ⟨had_injective ?_,rfl⟩
  cases b
  · exact h
  · change flip (had x) = flip (had y) at h
    simpa only [flip_flip] using congrArg flip h

theorem doubled_surjective {y : Z4} (hy : ∀ i, Odd (y i)) :
    ∃ (x : Z4) (b : Bool), Odd (∑ i, x i) ∧ doubled x b = y := by
  by_cases hs : 4 ∣ ∑ i, y i
  · obtain ⟨x,hx,he⟩ := had_image hy hs
    exact ⟨x,false,hx,he⟩
  have hf : 4 ∣ ∑ i, flip y i := by
    have h0 := Int.odd_iff.mp (hy 0)
    have h1 := Int.odd_iff.mp (hy 1)
    have h2 := Int.odd_iff.mp (hy 2)
    have h3 := Int.odd_iff.mp (hy 3)
    rw [Fin.sum_univ_four] at hs
    simp [flip,Fin.sum_univ_four]
    omega
  obtain ⟨x,hx,he⟩ := had_image (flip_odd hy) hf
  exact ⟨x,true,hx,by simp [doubled,he,flip_flip]⟩

def IntegralShell (n : ℤ) := {x : Z4 // Odd (∑ i, x i) ∧ sq x = n}

def HalfShell (n : ℤ) := {y : Z4 // (∀ i, Odd (y i)) ∧ sq y = 4*n}

def shellMap (n : ℤ) (x : IntegralShell n × Bool) : HalfShell n :=
  ⟨doubled x.1.val x.2,doubled_odd x.1.property.1 x.2,
    by rw [doubled_sq,x.1.property.2]⟩

theorem shellMap_bijective (n : ℤ) : Function.Bijective (shellMap n) := by
  constructor
  · rintro ⟨⟨x,hx,hxn⟩,b⟩ ⟨⟨y,hy,hyn⟩,c⟩ he
    obtain ⟨rfl,rfl⟩ := doubled_injective hx hy (congrArg Subtype.val he :
      doubled x b = doubled y c)
    rfl
  · rintro ⟨y,hy,hn⟩
    obtain ⟨x,b,hx,he⟩ := doubled_surjective hy
    have hx' := doubled_sq x b
    rw [he,hn] at hx'
    exact ⟨(⟨x,hx,by omega⟩,b),Subtype.ext he⟩

noncomputable def shellEquiv (n : ℤ) : IntegralShell n × Bool ≃ HalfShell n :=
  Equiv.ofBijective (shellMap n) (shellMap_bijective n)

instance integralShellFinite (n : ℤ) : Finite (IntegralShell n) := by
  have bound (x : IntegralShell n) (i : Fin 4) :
      x.val i ∈ Set.Icc (-n-1) (n+1) := by
    have h : x.val i ^ 2 ≤ n := by
      calc
        _ ≤ sq x.val :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x.val j)) (Finset.mem_univ i)
        _ = n := x.property.2
    exact ⟨by nlinarith [sq_nonneg (x.val i + 1)],by nlinarith [sq_nonneg (x.val i - 1)]⟩
  let f : IntegralShell n → Fin 4 → Set.Icc (-n-1) (n+1) :=
    fun x i => ⟨x.val i,bound x i⟩
  apply Finite.of_injective f
  intro x y h
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

instance halfShellFinite (n : ℤ) : Finite (HalfShell n) :=
  Finite.of_surjective _ (shellEquiv n).surjective

theorem shell_count (n : ℤ) :
    2 * Nat.card (IntegralShell n) = Nat.card (HalfShell n) := by
  rw [← Nat.card_congr (shellEquiv n),Nat.card_prod]
  simp [Nat.card_eq_fintype_card,mul_comm]

#print axioms doubled_sq
#print axioms shellMap_bijective
#print axioms integralShellFinite
#print axioms halfShellFinite
#print axioms shell_count

end Sharpness.ThetaFour
