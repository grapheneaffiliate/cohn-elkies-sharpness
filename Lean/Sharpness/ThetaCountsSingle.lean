import Sharpness.ThetaCountsBase
import Mathlib.RingTheory.PowerSeries.Basic

/-! Exact power series of integer, signed and half-integral four-blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Sharpness.ThetaFour
noncomputable section
open Packing.Asym
local notation "P" => PowerSeries ℝ

theorem coordinate_parity (z : ℤ) : z^2 % 2 = z % 2 := by
  rw [pow_two,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h]

theorem sq_parity (x : Z4) : sq x % 2 = (∑ i, x i) % 2 := by
  have h0 := coordinate_parity (x 0)
  have h1 := coordinate_parity (x 1)
  have h2 := coordinate_parity (x 2)
  have h3 := coordinate_parity (x 3)
  simp only [sq,Fin.sum_univ_four]
  omega

theorem blockWeight_false_iff (x : Z4) (n : ℕ) :
    blockWeight false x = n ↔ sq x = (n:ℤ) := by
  rw [← blockWeight_false]
  exact (Int.ofNat_inj).symm

theorem blockWeight_true_iff (x : Z4) (n : ℕ) :
    blockWeight true x = n ↔ sq (doubleShift x) = 4*(n:ℤ) := by
  rw [← blockWeight_true]
  omega

def halfMap (n : ℕ) (x : blockWeight true ⁻¹' {n}) : HalfShell n :=
  ⟨doubleShift x.val,doubleShift_odd _,(blockWeight_true_iff _ n).mp x.property⟩

theorem halfMap_bijective (n : ℕ) : Function.Bijective (halfMap n) := by
  constructor
  · intro x y he
    have h : doubleShift x.val = doubleShift y.val := congrArg Subtype.val he
    refine Subtype.ext (funext fun i => ?_)
    have hi := congrFun h i
    simp only [doubleShift] at hi
    omega
  · rintro ⟨y,hy,hn⟩
    let x : Z4 := fun i => (y i - 1) / 2
    have he : doubleShift x = y := by
      funext i
      have := Int.odd_iff.mp (hy i)
      simp only [doubleShift,x]
      omega
    refine ⟨⟨x,(blockWeight_true_iff x n).mpr ?_⟩,Subtype.ext he⟩
    rw [he,hn]

def halfEquiv (n : ℕ) : (blockWeight true ⁻¹' {n}) ≃ HalfShell n :=
  Equiv.ofBijective (halfMap n) (halfMap_bijective n)

instance blockFinite (b : Bool) (n : ℕ) : Finite (blockWeight b ⁻¹' {n}) := by
  cases b
  · have bound (x : blockWeight false ⁻¹' {n}) (i : Fin 4) :
        x.val i ∈ Set.Icc (-(n:ℤ)-1) ((n:ℤ)+1) := by
      have h : x.val i ^ 2 ≤ (n:ℤ) := by
        calc
          _ ≤ sq x.val :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x.val j)) (Finset.mem_univ i)
          _ = n := (blockWeight_false_iff _ n).mp x.property
      exact ⟨by nlinarith [sq_nonneg (x.val i + 1)],by nlinarith [sq_nonneg (x.val i - 1)]⟩
    let f : (blockWeight false ⁻¹' {n}) → Fin 4 → Set.Icc (-(n:ℤ)-1) ((n:ℤ)+1) :=
      fun x i => ⟨x.val i,bound x i⟩
    apply Finite.of_injective f
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  · exact Finite.of_equiv _ (halfEquiv n).symm

def rawCount (n : ℕ) : ℝ := Packing.Asym.mass (blockWeight false) (fun _ => 1) n

def U : P := PowerSeries.mk fun n => if n % 2 = 0 then rawCount n else 0
def V : P := PowerSeries.mk fun n => if n % 2 = 1 then rawCount n else 0

theorem raw_nonneg (n : ℕ) : 0 ≤ rawCount n := by
  rw [rawCount,mass_card]
  positivity

theorem U_nonneg (n : ℕ) : 0 ≤ U.coeff n := by
  rw [U,PowerSeries.coeff_mk]
  split; exacts [raw_nonneg _,le_rfl]

theorem V_nonneg (n : ℕ) : 0 ≤ V.coeff n := by
  rw [V,PowerSeries.coeff_mk]
  split; exacts [raw_nonneg _,le_rfl]

theorem U_odd (n : ℕ) : U.coeff (2*n+1) = 0 := by
  rw [U,PowerSeries.coeff_mk,ite_eq_right (by omega)]

theorem V_even (n : ℕ) : V.coeff (2*n) = 0 := by
  rw [V,PowerSeries.coeff_mk,ite_eq_right (by omega)]

theorem raw_eq (n : ℕ) : rawCount n = (U+V).coeff n := by
  rw [map_add,U,V,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem V_card (n : ℕ) : V.coeff n = (Nat.card (IntegralShell n) : ℝ) := by
  rw [V,PowerSeries.coeff_mk]
  by_cases he : n % 2 = 1
  · rw [ite_eq_left he,rawCount,mass_card]
    let e : (blockWeight false ⁻¹' {n}) ≃ IntegralShell n :=
      Equiv.subtypeEquiv (Equiv.refl Z4) (by
        intro x
        change blockWeight false x = n ↔ Odd (∑ i, x i) ∧ sq x = n
        rw [blockWeight_false_iff,Int.odd_iff,← sq_parity]
        exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩)
    rw [Nat.card_congr e]
  · have : IsEmpty (IntegralShell n) := by
      constructor
      rintro ⟨x,hx,hn⟩
      rw [Int.odd_iff,← sq_parity,hn] at hx
      omega
    rw [ite_eq_right he]
    simp

theorem block_half (n : ℕ) :
    Packing.Asym.mass (blockWeight true) (fun _ => 1) n = (2*V).coeff n := by
  rw [mass_card,Nat.card_congr (halfEquiv n),← shell_count,
      PowerSeries.coeff_ofNat_mul,V_card]
  push_cast
  rfl

theorem block_signed (n : ℕ) :
    Packing.Asym.mass (blockWeight false) (blockSign true) n = (U-V).coeff n := by
  have h (x : blockWeight false ⁻¹' {n}) : (∑ i, x.val i) % 2 = (n:ℤ) % 2 := by
    rw [← sq_parity,(blockWeight_false_iff _ n).mp x.property]
  rw [map_sub,U,V,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · simp only [he,↓reduceIte,zero_ne_one,sub_zero,rawCount,Packing.Asym.mass]
    apply tsum_congr
    intro x
    have hx := h x
    exact Even.neg_one_zpow (Int.even_iff.mpr (by omega))
  · simp only [he,one_ne_zero,↓reduceIte,zero_sub,rawCount,Packing.Asym.mass,← tsum_neg]
    apply tsum_congr
    intro x
    have hx := h x
    exact Odd.neg_one_zpow (Int.odd_iff.mpr (by omega))

#print axioms block_half
#print axioms block_signed
end
end Sharpness.ThetaFour
