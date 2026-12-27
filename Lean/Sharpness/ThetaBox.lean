import Sharpness.ThetaCountsLaw

/-! Counting four-square shells in a fixed finite box, up to its first missing radius. -/

set_option autoImplicit false
namespace Sharpness.ThetaFour

/-- Ordered signed integer vectors in the centered box. -/
def box (B : ℕ) : Finset Z4 :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(B : ℤ)) (B : ℤ)

/-- Integer-only check for the number of representations, with order and signs counted. -/
def boxCount (B j : ℕ) : ℕ :=
  ∑ x ∈ box B, if sq x = (j : ℤ) then 1 else 0

private theorem mem_box_of_sq {B j : ℕ} (hj : j < (B+1)^2) {x : Z4} (hx : sq x = (j : ℤ)) :
    x ∈ box B := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : |x i| ^ 2 < ((B : ℤ)+1)^2 := by
    rw [sq_abs]
    calc
      _ ≤ sq x := Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
      _ = (j : ℤ) := hx
      _ < ((B : ℤ)+1)^2 := by exact_mod_cast hj
  have := abs_lt.mp (lt_of_pow_lt_pow_left₀ 2 (by omega) hi)
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

/-- A single box works for every shell strictly below the first omitted axial point. -/
theorem rawCount_eq_box_of_lt {B j : ℕ} (hj : j < (B+1)^2) :
    rawCount j = (boxCount B j : ℝ) := by
  have he : blockWeight false ⁻¹' {j} =
      (↑((box B).filter (fun x => sq x = (j : ℤ))) : Set Z4) := by
    ext x
    change blockWeight false x = j ↔ x ∈ (box B).filter (fun y => sq y = (j : ℤ))
    rw [blockWeight_false_iff,Finset.mem_filter]
    exact ⟨fun hx => ⟨mem_box_of_sq hj hx,hx⟩,fun hx => hx.2⟩
  rw [rawCount,Packing.Asym.mass_card,he,boxCount,Finset.sum_boole,Nat.cast_id]
  exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_eq_finsetCard _)

theorem U_coeff_box_of_lt {B j : ℕ} (hj : j < (B+1)^2) :
    U.coeff j = if j % 2 = 0 then (boxCount B j : ℝ) else 0 := by
  rw [U,PowerSeries.coeff_mk,rawCount_eq_box_of_lt hj]

theorem V_coeff_box_of_lt {B j : ℕ} (hj : j < (B+1)^2) :
    V.coeff j = if j % 2 = 1 then (boxCount B j : ℝ) else 0 := by
  rw [V,PowerSeries.coeff_mk,rawCount_eq_box_of_lt hj]

theorem U_coeff_box {B j : ℕ} (hj : j ≤ B) :
    U.coeff j = if j % 2 = 0 then (boxCount B j : ℝ) else 0 :=
  U_coeff_box_of_lt (by nlinarith)

theorem V_coeff_box {B j : ℕ} (hj : j ≤ B) :
    V.coeff j = if j % 2 = 1 then (boxCount B j : ℝ) else 0 :=
  V_coeff_box_of_lt (by nlinarith)

open PowerSeries in
/-- The full box count is a coefficient of a fourth power of a one-variable sum. -/
theorem boxCount_eq_coeff (B j : ℕ) :
    (boxCount B j : ℝ) =
      coeff j ((∑ i ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (X : PowerSeries ℝ)^((i^2).toNat))^4) := by
  rw [Finset.sum_pow',map_sum,boxCount,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : (↑(∑ i, (x i ^ 2).toNat) : ℤ) = sq x := by
    rw [Nat.cast_sum,sq]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (sq_nonneg _)
  rw [Finset.prod_pow_eq_pow_sum,coeff_X_pow]
  split_ifs <;> first | omega | simp

open PowerSeries in
theorem rawCount_eq_coeff {B j : ℕ} (hj : j < (B+1)^2) :
    rawCount j = coeff j ((∑ i ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (X : PowerSeries ℝ)^((i^2).toNat))^4) :=
  (rawCount_eq_box_of_lt hj).trans (boxCount_eq_coeff B j)

theorem box_origin : boxCount 0 0 = 1 := by decide +kernel

theorem box_first_shell : boxCount 1 1 = 8 := by decide +kernel

theorem box_cutoff_strict : V.coeff 1 ≠ (boxCount 0 1 : ℝ) := by
  rw [show boxCount 0 1 = 0 by decide +kernel,Nat.cast_zero]
  exact ne_of_gt V_one_pos

#print axioms rawCount_eq_box_of_lt
#print axioms U_coeff_box_of_lt
#print axioms V_coeff_box_of_lt
#print axioms U_coeff_box
#print axioms V_coeff_box
#print axioms boxCount_eq_coeff
#print axioms rawCount_eq_coeff
#print axioms box_origin
#print axioms box_first_shell
#print axioms box_cutoff_strict
end Sharpness.ThetaFour
