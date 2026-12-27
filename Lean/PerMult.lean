import PerExact

/-! Integer multiples of lattices, and the reciprocal scaling convention. -/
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

def mult (L : Submodule ℤ (Space d)) (n : ℕ) : Submodule ℤ (Space d) :=
  L.map (n • LinearMap.id)

theorem mem_mult : x ∈ mult L n ↔ ∃ y ∈ L, n • y = x := Iff.rfl

theorem mult_of_mem (n : ℕ) (hx : x ∈ L) : n • x ∈ mult L n := ⟨x,hx,rfl⟩

theorem mult_le (L : Submodule ℤ (Space d)) (n : ℕ) : mult L n ≤ L := by
  rintro _ ⟨x,hx,rfl⟩
  exact L.smul_of_tower_mem n hx

theorem mult_dvd (L : Submodule ℤ (Space d)) (h : n ∣ m) : mult L m ≤ mult L n := by
  obtain ⟨k,rfl⟩ := h
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_mult.mp hz
  rw [mul_smul]
  exact mult_of_mem _ (L.smul_of_tower_mem k hx)

theorem dual_mult : x ∈ dual (mult L n) ↔ n • x ∈ dual L := by
  constructor
  · intro hx y hy
    obtain ⟨m,hm⟩ := dual_pair hx (mult_of_mem _ hy)
    rw [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right] at hm
    exact ⟨m,by rwa [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left]⟩
  intro hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_mult.mp hy
  obtain ⟨m,hm⟩ := dual_pair hx hv
  rw [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left] at hm
  exact ⟨m,by rwa [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right]⟩

theorem discrete_mono [DiscreteTopology L] (hl : J ≤ L) : DiscreteTopology J := by
  obtain ⟨r,hr,hs⟩ := positive_spacing L
  refine discreteTopology_iff_isOpen_singleton.mpr fun u => Metric.isOpen_singleton_iff.mpr ?_
  refine ⟨r,hr,?_⟩
  intro v hv
  apply Subtype.ext
  by_contra hn
  exact (hs (hl v.property) (hl u.property) hn).not_gt hv

instance mult_discrete (L : Submodule ℤ (Space d)) [DiscreteTopology L] (n : ℕ) :
    DiscreteTopology (mult L n) := discrete_mono (mult_le _ _)

instance mult_full (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]
    (n : ℕ) [NeZero n] : IsZLattice ℝ (mult L n) := by
  constructor
  apply top_unique
  rw [← IsZLattice.span_top (K:=ℝ) (L:=L)]
  refine Submodule.span_le.mpr (fun x hx => ?_)
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  let V := Submodule.span ℝ (mult L n : Set (Space d))
  have he : n • x ∈ V := Submodule.subset_span (mult_of_mem _ hx)
  rw [← Nat.cast_smul_eq_nsmul ℝ] at he
  exact (inv_smul_smul₀ hp x) ▸ V.smul_mem (n:ℝ)⁻¹ he

theorem reps_mult (ha : Arithmetic P f X) (hn : 0 < n) (hc : ScaledPeriods X n) :
    ∃ s, Reps (mult (hullZ X) n) X s := by
  let _ := hull_discrete ha.witness ha.rooted
  let _ := hull_lattice ha.witness ha.rooted
  let _ : NeZero n := ⟨hn.ne'⟩
  apply reps_exist P.hr ha.witness.sep
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_mult.mp hv
  exact hc _ hx

#print axioms dual_mult
#print axioms mult_full
#print axioms reps_mult
end Sharpness.Packing.Periodic
