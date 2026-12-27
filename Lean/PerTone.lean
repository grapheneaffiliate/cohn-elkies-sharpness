import PerChar

/-! A closed character support condition for infinite, pointwise summable expansions. -/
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

variable [NeZero n]

theorem sparse_dft {ι : Type*} (u : ZMod n → ℂ) (freq : ι → ZMod n) (c : ι → ℂ)
    (hs : ∀ j, HasSum (fun i => ZMod.stdAddChar (-(freq i * j))*c i) (u j))
    (hf : ∀ i, c i ≠ 0 → addOrderOf (freq i) ≤ m) (k : ZMod n)
    (hk : m < addOrderOf k) : ZMod.dft u k = 0 := by
  classical
  let F (s : Finset ι) (j : ZMod n) := ∑ i ∈ s, ZMod.stdAddChar (-(freq i*j))*c i
  have hF : Tendsto F atTop (𝓝 u) := tendsto_pi_nhds.mpr hs
  have hc : Continuous (fun v : ZMod n → ℂ => ZMod.dft v k) := by
    simp only [ZMod.dft_apply,smul_eq_mul]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply _)
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.comp hF) ?_
  have he : (fun v : ZMod n → ℂ => ZMod.dft v k) ∘ F = (fun _ => (0 : ℂ)) := by
    funext s
    have h := (Slices.finiteFamily (fun i : s => freq i) (fun i => c i) m
      (fun i => hf i) k hk).2
    have hs' (j : ZMod n) : F s j =
        ∑ i : s, ZMod.stdAddChar (-(freq i * j))*c i :=
      (s.sum_attach (fun i => ZMod.stdAddChar (-(freq i * j))*c i)).symm
    simp only [Function.comp_apply,funext hs']
    exact h
  rw [he]
  exact tendsto_const_nhds

theorem max_order (g : Space d → ZMod n) (hX : X.Nonempty) :
    ∃ x ∈ X, ∀ y ∈ X, addOrderOf (g y) ≤ addOrderOf (g x) := by
  classical
  let J := (g '' X).toFinite
  obtain ⟨z,hz⟩ := hX.image g
  obtain ⟨u,hu,hh⟩ := J.toFinset.exists_max_image addOrderOf
    ⟨z,J.mem_toFinset.mpr hz⟩
  obtain ⟨x,hx,rfl⟩ := J.mem_toFinset.mp hu
  exact ⟨x,hx,fun y hy => hh _ (J.mem_toFinset.mpr ⟨y,hy,rfl⟩)⟩

#print axioms sparse_dft
#print axioms max_order
end Sharpness.Packing.Periodic
