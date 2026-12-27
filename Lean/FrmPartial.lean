import FrmChart
import Sharpness.CETorus

/-! The odd neighbor is used only through two cosets and integral scalar products. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


structure PartialFrame (L : Submodule ℤ (Space 8)) (e : Orientation) (k : ℕ) : Prop where
  pos : 0 < k
  mem : ∀ i : Fin 8, i.val < k → axis e i + axis e 0 ∈ L

variable {e : Orientation}

theorem start [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (he : EvenGrid L) :
    ∃ e, PartialFrame L e 1 := by
  obtain ⟨u,hu,hn⟩ := four_vector hc he
  let v : Space 8 := EuclideanSpace.single 0 1
  let w := (1/2:ℝ) • u
  have heq : ‖v‖ = ‖w‖ := by
    have hr : ‖u‖ = 2 := by nlinarith [norm_nonneg u]
    simp [v,w,norm_smul,hr]
  let e : Orientation := (ℝ ∙ (v-w))ᗮ.reflection
  refine ⟨e,by decide,fun i hi => ?_⟩
  have h0 : i = 0 := by ext;change i.val = 0;omega
  have he0 : axis e 0 = w := by
    change (ℝ ∙ (v-w))ᗮ.reflection.symm v = w
    rw [Submodule.reflection_symm,Submodule.reflection_sub heq]
  rw [h0,he0,show w+w = u by unfold w;module]
  exact hu

theorem PartialFrame.double (hf : PartialFrame L e k) : axis e 0 + axis e 0 ∈ L :=
  hf.mem 0 hf.pos

theorem EvenGrid.not_unit (he : EvenGrid L) (hn : ‖x‖ = 1) : x ∉ L := by
  intro hx
  obtain ⟨m,hm⟩ := he x hx
  rw [hn,one_pow] at hm
  have h : (1:ℕ) = 2*m := by exact_mod_cast hm
  omega

def Extra (L : Submodule ℤ (Space 8)) (e : Orientation) (x : Space 8) : Prop :=
  x ∈ L ∨ x + axis e 0 ∈ L

theorem PartialFrame.dot (hf : PartialFrame L e k) (hi : IntegralHull L)
    (hz : Extra L e x) {i : Fin 8} (hlt : i.val < k) :
    ∃ m : ℤ, ⟪axis e i,x⟫ + ⟪axis e 0,x⟫ = m := by
  rcases hz with hz|hz
  · rw [← inner_add_left]
    exact hi _ (hf.mem i hlt) _ hz
  obtain ⟨m,hm⟩ := hi _ (hf.mem i hlt) _ hz
  rw [inner_add_right,inner_add_left,inner_add_left,axis_pair,axis_pair] at hm
  by_cases h : i = 0
  · refine ⟨m-2,?_⟩
    simp only [ite_eq_left h,ite_true,Int.cast_sub,Int.cast_ofNat] at hm ⊢
    linarith
  · refine ⟨m-1,?_⟩
    simp only [ite_eq_right h,ite_true,Int.cast_sub,Int.cast_one] at hm ⊢
    linarith


#print axioms start
#print axioms PartialFrame.double
#print axioms EvenGrid.not_unit
#print axioms PartialFrame.dot
end Sharpness.Packing.Frame
