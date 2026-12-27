import PerLattice

/-! Dual characters separate points for every full lattice. -/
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

open Set Algebra Submodule

theorem phase_shift (L : Submodule ℤ (Space d)) (u : dual L)
    (i : L) (x : Space d) : phase u ((i:Space d)+x) = phase u x := by
  rw [phase_same,add_sub_cancel_right]
  exact dual_rev i.property u.property

theorem freq_exists (L : Submodule ℤ (Space d)) (u : dual L) :
    ∃ G : C(Tor L,ℂ), ∀ x, G (project L x) = phase u x := by
  exact descends L (phase u) (by unfold phase; fun_prop) (phase_shift L u)

def frequency (L : Submodule ℤ (Space d)) (u : dual L) :=
  (freq_exists L u).choose

theorem frequency_eval (L : Submodule ℤ (Space d)) (u : dual L) (x : Space d) :
    frequency L u (project L x) = phase u x := (freq_exists L u).choose_spec x

variable (L : Submodule ℤ (Space d))

theorem freq_neg (i : dual L) :
    frequency L (-i) = star (frequency L i) := by
  apply char_ext
  intro x
  rw [ContinuousMap.star_apply,frequency_eval,frequency_eval]
  change phase (-(i:Space d)) x = conj (phase (i:Space d) x)
  simp [phase,inner_neg_left,← Complex.exp_conj]
  rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]

def freqAlg : StarSubalgebra ℂ C(Tor L,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (frequency L))
  star_mem' := by
    change Algebra.adjoin ℂ (range (frequency L)) ≤ star (Algebra.adjoin ℂ (range (frequency L)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    exact Algebra.subset_adjoin ⟨-n,freq_neg L n⟩

theorem freqAlg_span : (freqAlg L).toSubalgebra.toSubmodule =
    Submodule.span ℂ (range (frequency L)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_) subset_span
  · apply char_ext
    intro x
    rw [frequency_eval]
    simp [phase]
  · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m+n,?_⟩
    apply char_ext
    intro x
    change frequency L (m+n) (project L x) = frequency L m (project L x) * frequency L n (project L x)
    rw [frequency_eval,frequency_eval,frequency_eval]
    exact phase_add_left _ _ _

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem freq_separates :
    (freqAlg L).SeparatesPoints := by
  intro x y
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      intro hxy
      have hn : x-y ∉ L := fun h => hxy (QuotientAddGroup.eq_iff_sub_mem.mpr h)
      have ht : x-y ∉ dual (dual L) := by rwa [dual_dual]
      change ¬ (∀ u ∈ dual L, ∃ n : ℤ, ⟪x-y,u⟫ = n) at ht
      push Not at ht
      obtain ⟨u,hu,h⟩ := ht
      let i : dual L := ⟨u,hu⟩
      refine ⟨_, ⟨frequency L i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩, ?_⟩
      change frequency L i (project L x) ≠ frequency L i (project L y)
      rw [frequency_eval,frequency_eval,Ne,phase_same]
      exact fun ⟨n,he⟩ => h n he

theorem frequency_density :
    (Submodule.span ℂ (range (frequency L))).topologicalClosure = ⊤ := by
  let _ := tor_compact L
  rw [← freqAlg_span]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (freq_separates L))

#print axioms frequency_density
end Sharpness.Packing.Periodic
