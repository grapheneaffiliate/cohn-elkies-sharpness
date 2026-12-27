import BlkPair

/-! Explicit nonzero quartic test for a block with a strict first gap. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


theorem example_jet :
    ∃ w f g h, Jet w f g h ∧ Piece (Pin w f) 2 1 1 0 1 ∧ w (1/2) = 1/16 := by
  let w := fun x : ℝ => x^4 - 2*x^3 + x^2
  let f := fun x : ℝ => 4*x^3 - 6*x^2 + 2*x
  let g := fun x : ℝ => 12*x^2 - 12*x + 2
  let h := fun x : ℝ => 24*x - 12
  refine ⟨w,f,g,h,⟨?_,?_,?_,by unfold h;fun_prop⟩,
    ⟨by norm_num [Pin,w,f],by norm_num,1,by norm_num,by norm_num,
      .start (by norm_num [Pin,w,f])⟩,by norm_num [w]⟩
  · intro x
    have e := hasDerivAt_id' x
    convert ((e.pow 4).sub ((e.pow 3).const_mul (2:ℝ))).add (e.pow 2) using 1
    unfold f
    ring
  · intro x
    have e := hasDerivAt_id' x
    convert (((e.pow 3).const_mul (4:ℝ)).sub ((e.pow 2).const_mul (6:ℝ))).add
      (e.const_mul (2:ℝ)) using 1
    unfold g
    ring
  intro x
  have e := hasDerivAt_id' x
  convert (((e.pow 2).const_mul (12:ℝ)).sub (e.const_mul (12:ℝ))).add_const 2 using 1
  unfold h
  ring

theorem example_strict : ∃ k ε, (freq 2)^2 < k ∧ 0 < ε ∧ Coercive 2 1 1 k ε := by
  obtain ⟨_,_,hs,h⟩ := gain (A:=2) (H:=1) (D:=1) one_pos one_pos (by norm_num)
  obtain ⟨k,hk,hk'⟩ := exists_between (hs (by norm_num))
  obtain ⟨ε,he,hc⟩ := h _ hk'
  exact ⟨k,ε,hk,he,hc⟩


#print axioms example_jet
#print axioms example_strict
end Sharpness.Packing.Clamp
