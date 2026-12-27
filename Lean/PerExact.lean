import PerVolume
import Sharpness.GridDimensions

/-! Two exact grids of reciprocal steps force the normalized even certificate and the selected dimensions. -/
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

variable {P : Rigid.Params}

theorem singleton_reps (L : Submodule ℤ (Space d)) : Reps L (L : Set (Space d)) {0} := by
  classical
  constructor
  · intro x hx
    rw [mem_coe,mem_singleton] at hx
    exact hx ▸ L.zero_mem
  · intro x hx y
    exact ⟨fun h => by change y ∈ L;simpa only [add_sub_cancel_right] using L.sub_mem h hx,
      fun h => L.add_mem h hx⟩
  · exact fun x hx => ⟨0,mem_singleton_self _,by rwa [sub_zero]⟩
  exact fun x hx y hy _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem ExactSteps.whole (he : ExactSteps L s X a b) (h : Reps L X s)
    (ha : Arithmetic P f X) : X = (hullZ X : Set (Space d)) := by
  let _ := hull_discrete ha.witness ha.rooted
  refine Set.Subset.antisymm (fun _ hx => in_hull ha.rooted hx) ?_
  intro x hx
  obtain ⟨r,hr,hs⟩ := positive_spacing (hullZ X)
  have ht : X ∪ {x} ⊆ (hullZ X : Set (Space d)) :=
    Set.union_subset (fun _ hu => in_hull ha.rooted hu) (Set.singleton_subset_iff.mpr hx)
  exact h.every ha.rooted hr (fun _ hu _ hv hn => hs (ht hu) (ht hv) hn)
    (fun _ hw => phase_of_integral (dual_pair (he.support h ha.rooted hw) ((hullZ X).neg_mem hx)))

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem ExactSteps.scale [DiscreteTopology (hullZ X)] [IsZLattice ℝ (hullZ X)]
    (he : ExactSteps L s X a b) (h : Reps L X s)
    (h₀ : 0 ∈ X) (hd : 0 < d) (hv : ZLattice.covolume (hullZ X) volume = 1) : a = 2 := by
  have hi : IntegralAt (dual (hullZ X)) (b/2) :=
    fun _ hx _ hy => he.pair h h₀ (h.active_sub h₀ hx) hy
  have hv' := covol_dual (hullZ X)
  rw [hv,mul_one] at hv'
  have hl := step_upper hd hv (he.integral h₀) (half_pos he.left)
  have hr := step_upper hd hv' hi (half_pos he.right)
  linarith only [hl,mul_le_mul_of_nonneg_left hr he.left.le,he.product]

theorem ExactSteps.certificate (he : ExactSteps L s X a b) (h : Reps L X s)
    (ha : Arithmetic P f X) (hd : 0 < d) : EvenCertificate d P.r := by
  let _ := hull_discrete ha.witness ha.rooted
  let _ := hull_lattice ha.witness ha.rooted
  have hw := ha.witness
  rw [he.whole h ha] at hw
  have hv := intensity (singleton_reps (hullZ X)) hw
  rw [card_singleton,Nat.cast_one] at hv
  have hl := he.scale h ha.rooted hd hv
  subst a
  have hi : IntegralHull (hullZ X) := by
    simpa only [IntegralAt,IntegralHull,show (2:ℝ)/2 = 1 by norm_num,one_mul] using
      he.integral ha.rooted
  refine ⟨hullZ X,inferInstance,inferInstance,hi,hv,?_,hw.sep⟩
  intro x hx
  obtain ⟨m,hm⟩ := he.space x ((he.whole h ha).symm ▸ hx) 0 ha.rooted
  rw [sub_zero] at hm
  have hn : (0:ℝ) ≤ m := by linarith only [hm,sq_nonneg ‖x‖]
  have hn' : 0 ≤ m := by exact_mod_cast hn
  exact ⟨m.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg hn',hm]⟩

theorem ExactSteps.dimensions (he : ExactSteps L s X a b) (h : Reps L X s)
    (ha : Arithmetic P f X) (hd : 0 < d) (hp : P.r = unitRadius d) :
    d = 8 ∨ d = 24 := even_certificate_dimensions hd (hp ▸ he.certificate h ha hd)

#print axioms ExactSteps.whole
#print axioms ExactSteps.certificate
#print axioms ExactSteps.dimensions
end Sharpness.Packing.Periodic
