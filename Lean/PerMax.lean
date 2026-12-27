import PerPair

/-! Maximal integral overlattices, with no local-field assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}

def Saturated (L : Submodule ℤ (Space d)) (a : ℝ) : Prop :=
  Maximal (fun J => Form J a) L

theorem Form.saturate (h : Form L a) : ∃ J, L ≤ J ∧ Saturated J a := by
  apply zorn_le_nonempty₀ {J | Form J a} _ L h
  intro c hc hd y hy
  refine ⟨sSup c,⟨h.pos,?_⟩,fun _ hz => le_sSup hz⟩
  intro x hx
  obtain ⟨J,hJ,hx⟩ := (Submodule.mem_sSup_of_directed ⟨_,hy⟩ hd.directedOn).mp hx
  exact (show Form J a from hc hJ).integral _ hx

theorem Form.discrete (h : Form L a) : DiscreteTopology L := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun u => Metric.isOpen_singleton_iff.mpr ?_
  have ha := h.pos
  refine ⟨Real.sqrt (2/a),by positivity,fun v hv => ?_⟩
  apply Subtype.ext
  by_contra hn
  let z : Space d := v.val-u.val
  obtain ⟨m,hm⟩ := h.integral z (L.sub_mem v.property u.property)
  have hp : 0 < Q a z := by
    have hne : z ≠ 0 := sub_ne_zero.mpr hn
    unfold Q
    positivity
  have hp' : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by rwa [← hm])
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
  change dist (v:Space d) (u:Space d) < _ at hv
  rw [dist_eq_norm,Real.lt_sqrt (norm_nonneg _),lt_div_iff₀ ha] at hv
  rw [← hm,Q] at h1
  dsimp only [z] at h1
  nlinarith

theorem full_mono [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology J]
    (hl : L ≤ J) : IsZLattice ℝ J := by
  constructor
  apply top_unique
  rw [← IsZLattice.span_top (K:=ℝ) (L:=L)]
  exact Submodule.span_mono hl

theorem Saturated.include_vector (hs : Saturated L a)
    (hq : ∃ m : ℤ, Q a x = m) (hp : ∀ y ∈ L, ∃ m : ℤ, Bval a x y = m) : x ∈ L := by
  have h : Form L a := hs.1
  suffices hf : Form (L ⊔ Submodule.span ℤ {x}) a from
    hs.2 hf le_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
  obtain ⟨k,hk⟩ := hq
  refine ⟨h.pos,fun z hz => ?_⟩
  obtain ⟨y,hy,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨j,hj⟩ := h.integral y hy
  obtain ⟨m,hm⟩ := hp y hy
  refine ⟨j+i^2*k+i*m,?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ,Q_sum,hj,Q_smul,hk,Bval,real_inner_smul_right,
    real_inner_comm]
  rw [Bval] at hm
  push_cast
  rw [← hm]
  ring

#print axioms Form.saturate
#print axioms Form.discrete
#print axioms full_mono
#print axioms Saturated.include_vector
end Sharpness.Packing.Periodic
