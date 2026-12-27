import Sharpness.CEAmbient
import Sharpness.CEDual
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Characters on a self-dual torus. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Sharpness.Packing
open MeasureTheory Set Filter Topology ZSpan Module Real
open scoped ComplexConjugate RealInnerProductSpace
variable {d : ℕ}
abbrev Tor (L : Submodule ℤ (Space d)) := Space d ⧸ L.toAddSubgroup
def project (L : Submodule ℤ (Space d)) : C(Space d,Tor L) :=
  ⟨QuotientAddGroup.mk,QuotientAddGroup.continuous_mk⟩

theorem tor_compact (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    CompactSpace (Tor L) := by
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  have hc := (fundamentalDomain_isBounded B).isCompact_closure.image (project L).continuous
  have he : project L '' closure (fundamentalDomain B) = univ := by
    apply eq_univ_of_forall
    intro q
    induction q using QuotientAddGroup.induction_on with
    | _ x =>
      refine ⟨fract B x, subset_closure (fract_mem_fundamentalDomain B x), ?_⟩
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change fract B x - x ∈ L
      rw [fract_apply, sub_right_comm,sub_self,zero_sub]
      have hf := (ZSpan.floor B x).property
      exact L.neg_mem ((show Submodule.span ℤ (range B) ≤ L from
        (b.ofZLatticeBasis_span ℝ L).le) hf)
  exact ⟨he ▸ hc⟩

theorem descends (L : Submodule ℤ (Space d)) (g : Space d → ℂ) (hg : Continuous g)
    (hp : ∀ i : L, ∀ x : Space d, g ((i:Space d)+x) = g x) :
    ∃ G : C(Tor L,ℂ), ∀ x : Space d, G (project L x) = g x := by
  let p := project L
  have hq : IsQuotientMap p := QuotientAddGroup.isQuotientMap_mk _
  let f : C(Space d,ℂ) := ⟨g,hg⟩
  have h : Function.FactorsThrough f p := by
    intro x y he
    have hm : x-y ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp he
    simpa [f] using hp ⟨_,hm⟩ y
  exact ⟨hq.lift f h,fun x => DFunLike.congr_fun (hq.lift_comp f h) x⟩

theorem phase_same (u x y : Space d) :
    phase u x = phase u y ↔ ∃ n : ℤ, ⟪x-y,u⟫ = n := by
  rw [phase,phase,Complex.exp_eq_exp_iff_exists_int,real_inner_comm u (x-y),inner_sub_right]
  push_cast
  constructor
  · rintro ⟨n,h⟩
    refine ⟨-n,?_⟩
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ (show (2 : ℂ) * π * Complex.I ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
    linear_combination -h
  · rintro ⟨n,h⟩
    refine ⟨-n,?_⟩
    have hh := congrArg Complex.ofReal h
    push_cast at hh ⊢
    linear_combination -2 * (π : ℂ) * Complex.I * hh

def IntegralHull (L : Submodule ℤ (Space d)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x,y⟫ = m

theorem phase_period (L : Submodule ℤ (Space d)) (hi : IntegralHull L) (u : L)
    (i : L) (x : Space d) : phase u ((i:Space d)+x) = phase u x := by
  rw [phase_same,add_sub_cancel_right]
  exact hi _ i.property _ u.property

theorem char_exists (L : Submodule ℤ (Space d)) (hi : IntegralHull L) (u : L) :
    ∃ G : C(Tor L,ℂ), ∀ x, G (project L x) = phase u x := by
  exact descends L (phase u) (by unfold phase; fun_prop) (phase_period L hi u)

def character (L : Submodule ℤ (Space d)) (hi : IntegralHull L) (u : L) :=
  (char_exists L hi u).choose

theorem character_eval (L : Submodule ℤ (Space d)) (hi : IntegralHull L) (u : L) (x : Space d) :
    character L hi u (project L x) = phase u x := (char_exists L hi u).choose_spec x

#print axioms tor_compact
#print axioms descends
#print axioms phase_same
#print axioms phase_period
#print axioms character_eval

end Sharpness.Packing
