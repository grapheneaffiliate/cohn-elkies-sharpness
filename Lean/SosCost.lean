import SosValue

/-! Integer comparisons for the two final objectives. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

variable {A B E : ℤ} {p q : Row} {Y : Terms} {D₀ D₁ F₀ F₁ L M : Bi}

theorem of_checks (hab : 0 < A ∧ A < B ∧ B ≤ S*16) (h0 : 0 < ent q 0)
    (hq : specOk q D₀ D₁ = true) (hd : dualOk d q p = true)
    (hf : farOk B p F₀ F₁ = true)
    (hk : kernelsOk d Y = true)
    (ht : ∀ {x y t : ℝ}, iR A ≤ iR S * x → iR A ≤ iR S * y →
      iR S * x ≤ iR B → iR S * y ≤ iR B → t*t ≤ x*y → iR A ≤ iR S * (x+y-t-t) →
      whole iR x y t Y < 0)
    (he : expOk A E = true) (hl : linkOk A B E p Y L M = true) :
    Rule d A B p q Y := by
  have ha : 0 < iR A := by unfold iR;exact_mod_cast hab.1
  have hb : 0 < iR B := by unfold iR;exact_mod_cast hab.1.trans hab.2.1
  exact ⟨ha,hb,by unfold iR;exact_mod_cast h0,hd,fun _ => spec_nonneg hq,
    fun _ => far_nonpos hf,hk,ht,link_bound he ha.le hl⟩

theorem cost_three (h : Rule 3 A B p q Y) (hr : A*10^10 ≤ 31415926536*S)
    (ho : A * obj p Y * 10000001 * 10^6 < S * 6 * mass q * 10000000 * 770271) :
    LowRanks.ballVolume 3 * (density 3 2).toReal < 770271 / 10^6 := by
  have hh := h.normalized (by decide)
  rw [factor_three h.lo] at hh
  have hp := h.mass_pos
  have hs := scale_pos
  have hu : 0 < iR (obj p Y) := by rw [objective];exact h.loss_pos
  have ha := h.lo
  have hc : iR A * iR (obj p Y) * 10000001 * 10^6 <
      iR S * 6 * iR (mass q) * 10000000 * 770271 := by
    unfold iR
    exact_mod_cast ho
  refine hh.trans_lt ?_
  calc
    _ ≤ iR A/iR S/6 * (10000001/10000000) * (iR (obj p Y)/iR (mass q)) := by
      gcongr
      exact radius_cap hr
    _ < _ := by
      field_simp
      linarith only [hc]

theorem cost_four (h : Rule 4 A B p q Y)
    (ho : A^2 * obj p Y * 10^6 < S^2 * 32 * mass q * 636108) :
    LowRanks.ballVolume 4 * (density 4 2).toReal < 636108 / 10^6 := by
  have hh := h.normalized (by decide)
  rw [factor_four h.lo] at hh
  have hp := h.mass_pos
  have hs := scale_pos
  have hc : (iR A)^2 * iR (obj p Y) * 10^6 <
      (iR S)^2 * 32 * iR (mass q) * 636108 := by
    unfold iR
    exact_mod_cast ho
  refine hh.trans_lt ?_
  field_simp
  linarith only [hc]

#print axioms of_checks
#print axioms cost_three
#print axioms cost_four
end Sharpness.Packing.CdLS
