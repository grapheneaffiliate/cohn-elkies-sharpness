import Sharpness.ThetaCounts
import Sharpness.ThetaShift
import Sharpness.ThetaExchange

/-! The concrete block Poisson law and exchange of symmetric theta factors. -/

set_option autoImplicit false
namespace Sharpness.ThetaFour
noncomputable section
open Packing Packing.Asym

theorem block_law {h : ℕ} {e : Space (4*h)} (he : ‖e‖ = 1) :
    BlockLaw h (integerShell e) (U+V) (U-V) (2*V) := by
  intro s
  have ht := ThetaShift.shifted s he
  rw [show Asym.mass (weight s) (fun _ => 1) =
      coeffs (∏ i, if s i then 2*V else U+V) from funext (mass_shifted s),
      show Asym.mass (weight (fun _ : Fin h => false)) (sign s) =
      coeffs (∏ i, if s i then U-V else U+V) from funext (mass_signed s)] at ht
  exact ht

theorem theta_exchange {h : ℕ} {e : Space (4*h)} (he : ‖e‖ = 1) (w : ℕ → ℝ) :
    Pair (integerShell e) (homogeneous h w (U-V) (2*V)) (homogeneous h w (2*V) (U-V)) :=
  Asym.exchange (by ring) (block_law he) w

theorem U_zero : U.coeff 0 = 1 := by
  have hz : Nat.card (blockWeight false ⁻¹' {(0:ℕ)}) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0,(blockWeight_false_iff _ _).mpr (by simp [sq])⟩,?_⟩
    intro y
    apply Subtype.ext
    funext i
    have he : sq y.val = 0 := by
      simpa only [Nat.cast_zero] using (blockWeight_false_iff _ 0).mp y.property
    have hl : y.val i ^ 2 ≤ sq y.val :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y.val j)) (Finset.mem_univ i)
    change y.val i = 0
    nlinarith
  rw [U,PowerSeries.coeff_mk,ite_eq_left (by decide),rawCount,mass_card,hz,Nat.cast_one]

theorem V_one_pos : 0 < V.coeff 1 := by
  have h : Nonempty (IntegralShell ((1:ℕ):ℤ)) := by
    refine ⟨⟨![1,0,0,0],?_,?_⟩⟩
    · norm_num [Int.odd_iff,Fin.sum_univ_four]
    · norm_num [sq,Fin.sum_univ_four]
  rw [V_card]
  exact_mod_cast (Nat.card_pos (α := IntegralShell ((1:ℕ):ℤ)))

theorem signed_one_negative : Asym.mass (blockWeight false) (blockSign true) 1 < 0 := by
  rw [block_signed,map_sub,show U.coeff 1 = 0 from U_odd 0,zero_sub]
  exact neg_neg_of_pos V_one_pos

#print axioms U_zero
#print axioms V_one_pos
#print axioms signed_one_negative
#print axioms block_law
#print axioms theta_exchange
end
end Sharpness.ThetaFour
