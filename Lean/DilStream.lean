import DilSpacing

/-! Pass from point counts and a finite lattice bound to an inequality on radii. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}
variable {ρ : ℕ → ℝ} {A c : ℝ} {F : ℝ → ℝ}

structure Stream (d : ℕ) (ρ : ℕ → ℝ) (F : ℝ → ℝ) (A c : ℝ) : Prop extends Spacing ρ A where
  hc : 0 < c
  cont : Continuous F
  nn : ∀ r, 0 ≤ F r
  bound : ∀ u : ℝ, 1 ≤ u → u ≤ 3/2 → ∀ I : Finset ℕ,
    ∑ i ∈ I, ρ i ^ (d-2) * F (u*ρ i) ≤ c*(u-1)^2

theorem stream (hf : Continuous f) (hr : Function.IsRadial f) (hb : Budget f Y)
    (hs : Supply Y) {e : Space d} (he : ‖e‖ = 1) :
    ∃ (ρ : ℕ → ℝ) (F : ℝ → ℝ) (A c : ℝ), (∀ x : Space d, F ‖x‖ = ‖f x‖) ∧
      Stream d ρ F A c := by
  classical
  obtain ⟨H,M,hH,hM,h⟩ := hb
  obtain ⟨ρ,A,c,t,hρ,hc,ht⟩ := radii hs hH
  let F (v : ℝ) := ‖f (v • e)‖
  have hv (x : Space d) : F ‖x‖ = ‖f x‖ :=
    congrArg norm (hr (by simp [norm_smul,he]))
  refine ⟨ρ,F,A,M/c,hv,hρ,div_pos hM hc,by unfold F;fun_prop,fun _ => norm_nonneg _,?_⟩
  intro u hu hu' I
  have hx : ∀ x ∈ I.biUnion t, x ∈ Y ∧ H < ‖x‖ := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact ⟨((ht i).1 _ hi).1,((ht i).1 _ hi).2.1⟩
  have hd : (I:Set ℕ).PairwiseDisjoint t := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj => hij (hρ.strict.injective
      ((((ht i).1 _ hi).2.2).symm.trans (((ht j).1 _ hj).2.2)))
  have h₁ := h u hu hu' _ hx
  rw [sum_biUnion hd] at h₁
  rw [div_mul_eq_mul_div,le_div_iff₀' hc,mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) h₁
  have heq : ∑ x ∈ t i, ‖f (u • x)‖ = (t i).card * F (u*ρ i) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rw [← hv,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < u),((ht i).1 _ hx).2.2]
  rw [heq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht i).2 (norm_nonneg _)

#print axioms stream
end Sharpness.Packing.Periodic.Dilation
