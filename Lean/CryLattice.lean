import CryDense

/-! Full rank and discreteness of the period lattice, and finite coset coverage. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

theorem RelDense.span (h : RelDense X) : Submodule.span ℝ X = ⊤ := by
  obtain ⟨K,hK,hh⟩ := h
  let V := Submodule.span ℝ X
  apply Submodule.orthogonal_eq_bot_iff.mp
  by_contra hn
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let v := (2*K/‖x‖) • x
  have hv : ‖v‖ = 2*K := by
    have hp := norm_pos_iff.mpr hne
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*K/‖x‖),div_mul_cancel₀ _ hp.ne']
  have h₁ : v ∈ Vᗮ := Vᗮ.smul_mem _ hx
  obtain ⟨y,hy,hd⟩ := hh v
  have ho := (V.mem_orthogonal v).mp h₁ y (Submodule.subset_span hy)
  rw [dist_comm,dist_eq_norm] at hd
  have he := norm_sub_sq_real y v
  rw [ho,hv] at he
  nlinarith [sq_nonneg ‖y‖,norm_nonneg (y-v)]

theorem period_discrete (h : Witness P f X) (h₀ : 0 ∈ X) :
    DiscreteTopology (periods X) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun u => Metric.isOpen_singleton_iff.mpr ?_
  refine ⟨P.r,P.hr,?_⟩
  intro v hv
  apply Subtype.ext
  by_contra hn
  exact (h.sep (period_mem h₀ v.property) (period_mem h₀ u.property) hn).not_gt hv

theorem period_lattice (h : Witness P f X) (h₀ : 0 ∈ X) [DiscreteTopology (periods X)] :
    IsZLattice ℝ (periods X) := ⟨(period_cover h h₀).span⟩

def MotifCover (s : Finset (Space d)) (X : Set (Space d)) :=
  (s : Set (Space d)) ⊆ X ∧ ∀ x ∈ X, ∃ y ∈ s, x-y ∈ periods X

theorem finite_cover (h : Witness P f X) (h₀ : 0 ∈ X) :
    ∃ s, MotifCover s X := by
  obtain ⟨K,_,hk⟩ := period_cover h h₀
  refine ⟨view X 0 K,fun _ hx => ((mem_view P.hr h.sep).mp hx).1,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := hk x
  have hu : x-y ∈ X := (mem_period.mp hy (x-y)).mp (by rwa [sub_add_cancel])
  exact ⟨x-y,(mem_view P.hr h.sep).mpr ⟨hu,by rwa [dist_zero_right,← dist_eq_norm]⟩,
    by rwa [sub_sub_cancel]⟩

theorem periodic_of_equality (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)),
      P.r = unitRadius d ∧ 0 ∈ X ∧ Witness P f X ∧
      ∃ (_ : DiscreteTopology (periods X)) (_ : IsZLattice ℝ (periods X)) (s : Finset (Space d)),
        MotifCover s X := by
  obtain ⟨h',P,hP,f,_,h⟩ := witness_of_equality hd hr he
  obtain ⟨X,hx,hX⟩ := h.rooted
  let _ := period_discrete hX hx
  exact ⟨h',P,f,X,hP,hx,hX,inferInstance,period_lattice hX hx,finite_cover hX hx⟩

#print axioms periodic_of_equality
end Sharpness.Packing.Horizon.Crystal
