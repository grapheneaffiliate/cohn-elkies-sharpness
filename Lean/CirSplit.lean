import CirResidue

/-! Splitting a convergent lattice sum into complete residue classes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}

variable [NeZero q]

theorem red_eq (hx : x ∈ lattice B) (hy : y ∈ lattice B) :
    reduce B q x = reduce B q y ↔ x-y ∈ mult (lattice B) q := by
  have h := (lattice B).sub_mem hx hy
  have hs := red_add q h hy
  rw [sub_add_cancel] at hs
  rw [← red_zero h,hs,add_eq_right]

theorem lift_mod (hx : x ∈ lattice B) (q : ℕ) [NeZero q] :
    x - lift B (reduce B q x) ∈ mult (lattice B) q :=
  (red_eq hx (lift_mem _ _)).mp (red_lift _ _).symm

theorem lift_add (B : Basis (Fin d) ℝ (Space d)) (u v : Residues d q) :
    lift B (u+v)-(lift B u+lift B v) ∈ mult (lattice B) q := by
  rw [← red_eq (lift_mem _ _) ((lattice B).add_mem (lift_mem _ _) (lift_mem _ _)),
    red_add _ (lift_mem _ _) (lift_mem _ _),red_lift,red_lift,red_lift]

theorem decompose (B : Basis (Fin d) ℝ (Space d)) (q : ℕ) [NeZero q] :
    ∃ e : Residues d q × lattice B ≃ lattice B, ∀ u y,
      (e (u,y)).val = lift B u + q • (y:Space d) := by
  let g (u : Residues d q × lattice B) : lattice B :=
    ⟨lift B u.1 + q • (u.2:Space d),(lattice B).add_mem (lift_mem _ _)
      ((lattice B).smul_of_tower_mem _ u.2.property)⟩
  have hg (u : Residues d q) (y : lattice B) : reduce B q (g (u,y)) = u := by
    change reduce B q (lift B u+q • (y:Space d)) = u
    rw [red_add _ (lift_mem _ _) ((lattice B).smul_of_tower_mem q y.property),
      (red_zero ((lattice B).smul_of_tower_mem q y.property)).mpr (mult_of_mem _ y.property),
      add_zero,red_lift]
  have hi : Function.Injective g := by
    rintro ⟨u,x⟩ ⟨v,y⟩ he
    have hu : u = v := by rw [← hg u x,← hg v y,he]
    subst v
    have hx : q • (x:Space d) = q • (y:Space d) :=
      add_left_cancel (congrArg Subtype.val he :
        lift B u + q • (x:Space d) = lift B u + q • (y:Space d))
    have hl : x = y := Subtype.ext (by
      simpa only [part_nat] using congrArg (part q) hx)
    rw [hl]
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨y,hy,he⟩ := mem_mult.mp (lift_mod x.property q)
    refine ⟨(reduce B q x,⟨y,hy⟩),Subtype.ext ?_⟩
    change lift B (reduce B q x)+q • y = (x:Space d)
    rw [he,add_sub_cancel]
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩,fun _ _ => rfl⟩

theorem split_sum {f : Space d → ℂ} (q : ℕ) [NeZero q]
    (hf : Summable (fun x : lattice B => f x)) :
    (∑' x : lattice B, f x) =
      ∑ u : Residues d q, ∑' y : lattice B, f (lift B u+q • (y:Space d)) := by
  obtain ⟨e,he⟩ := decompose B q
  have ht : Summable (fun p => f (e p)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq (fun x : lattice B => f x),ht.tsum_prod,tsum_fintype]
  simp only [he]

#print axioms red_eq
#print axioms lift_add
#print axioms decompose
#print axioms split_sum
end Sharpness.Packing.Periodic.Circle
