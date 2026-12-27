import Sharpness.MirrorEval

/-! The normalized quotient increases with the number of factors. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Sharpness.Mellin.Mirror
open Finset

private theorem piece_pos (l : Bool) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    0 < piece l x t := by cases l <;> simp only [piece, Bool.false_eq_true,ite_true,ite_false] <;> positivity

private theorem ratio_eq {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    piece true x t / piece false x t =
      1 + t*(2/x+1/x^2)/((x+1)^2+t) := by
  simp only [piece,Bool.false_eq_true,ite_true,ite_false]
  have h : 0 < (x+1)^2+t := by positivity
  field_simp
  ring

private theorem ratio_anti {x y t : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    piece true y t / piece false y t ≤ piece true x t / piece false x t := by
  have hy := hx.trans_le hxy
  rw [ratio_eq hx ht,ratio_eq hy ht]
  gcongr

private theorem ratio_one {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    1 ≤ piece true x t / piece false x t := by
  rw [ratio_eq hx ht]
  exact le_add_of_nonneg_right (by positivity)

private def gain (x t : ℝ) := block true x t / block false x t

private theorem gain_ge {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : 1 ≤ gain x t := by
  rw [gain,block,block,mul_div_mul_comm]
  exact one_le_mul_of_one_le_of_one_le (ratio_one (by positivity) ht) (ratio_one (by positivity) ht)

private theorem gain_anti {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    gain y t ≤ gain x t := by
  have hy := hx.trans hxy
  rw [gain,gain,block,block,block,block,mul_div_mul_comm,mul_div_mul_comm]
  exact mul_le_mul (ratio_anti (by positivity) (by gcongr) ht)
    (ratio_anti (by positivity) (by gcongr) ht)
    (zero_le_one.trans (ratio_one (by positivity) ht))
    (zero_le_one.trans (ratio_one (by positivity) ht))

theorem blocks_pos (k : ℕ) (l : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 < blocks k l t := by
  exact prod_pos (fun j _ => mul_pos (piece_pos _ (by positivity) ht) (piece_pos _ (by positivity) ht))

theorem shape_lift {h k : ℕ} (hh : 0 < h) (hk : h ≤ k) {C : ℝ}
    (hs : Shape h C) : Shape k C := by
  intro t ht
  have inc : blocks h true t / blocks h false t ≤ blocks k true t / blocks k false t := by
    simp only [blocks,← prod_div_distrib]
    refine le_trans (b := ∏ j ∈ range h, gain ((j:ℝ)/k) t) ?_ ?_
    · refine prod_le_prod₀ (fun j _ => zero_le_one.trans (gain_ge (by positivity) ht))
        (fun j _ => gain_anti (by positivity) ?_ ht)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hk)
    · exact prod_le_prod_of_subset_of_one_le₀ (range_mono hk)
        (fun j _ => zero_le_one.trans (gain_ge (by positivity) ht))
        (fun j _ _ => gain_ge (by positivity) ht)
  rw [← le_div_iff₀ (blocks_pos k false ht),mul_div_assoc]
  refine (le_trans (b := (1+t/74)^10*(blocks h true t/blocks h false t)) ?_
    (mul_le_mul_of_nonneg_left inc (by positivity)))
  rw [← mul_div_assoc,le_div_iff₀ (blocks_pos h false ht)]
  exact hs t ht

theorem shape_five : Shape 20 (41/50) := by
  simpa using shape_of_check (by decide) (by decide) shape20

theorem shape_seven {k : ℕ} (hk : 28 ≤ k) : Shape k 3 := by
  simpa using shape_lift (by decide) hk (shape_of_check (by decide) (by decide) shape28)

theorem shape_twelve {k : ℕ} (hk : 48 ≤ k) : Shape k (11/2) := by
  simpa using shape_lift (by decide) hk (shape_of_check (by decide) (by decide) shape48)

#print axioms shape_lift
#print axioms shape_five
#print axioms shape_seven
#print axioms shape_twelve

end Sharpness.Mellin.Mirror
