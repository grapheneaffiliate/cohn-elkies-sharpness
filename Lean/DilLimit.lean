import DilCrop

/-! Pointwise transfer of the finite inequality to the optimizer. No endpoint summability is needed. -/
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

theorem both_limits (hf : DualApprox r f) :
    ∃ g : ℕ → 𝓢(Space d,ℂ), (∀ n, Feasible (g n) r) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      (∀ w, Tendsto (fun n => 𝓕 (g n) w) atTop (𝓝 (𝓕 f w))) := by
  let a (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg _ _ h₁ h₂ using (fun n : ℕ => hf (a n) n (by unfold a;positivity))
  refine ⟨g,hg,fun x => Metric.tendsto_nhds.mpr ?_,fun w => Metric.tendsto_nhds.mpr ?_⟩
  · intro e he
    filter_upwards [ha.eventually (gt_mem_nhds he),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ‖x‖)] with n hn hn'
    exact (h₂ n x hn').trans_lt hn
  intro e he
  filter_upwards [ha.eventually (gt_mem_nhds he)] with n hn
  exact (h₁ n w).trans_lt hn

theorem crop_limit [DiscreteTopology J] [IsZLattice ℝ J] (h : Reps J X s)
    (h₀ : 0 ∈ X) (hv : ZLattice.covolume J volume = s.card)
    (ht : ∀ x ∈ t, x ∈ J) (hk : ∀ w ∈ K, w ∈ dual (hullZ X))
    (hu : 0 < u) (hf : DualApprox r f)
    (hp : ∀ i : s × s, ∀ x ∈ J, x ∉ t → r ≤ ‖u • (x+diff i)‖) :
    (s.card:ℝ) * (∑ w ∈ K, (u^d)⁻¹ * (𝓕 f (u⁻¹ • w)).re) ≤
      samples s t (fun x => f (u • x)) := by
  obtain ⟨g,hg,h₁,h₂⟩ := both_limits hf
  refine le_of_tendsto_of_tendsto' (b:=atTop) (f:=fun n =>
    (s.card:ℝ) * (∑ w ∈ K, (u^d)⁻¹ * (𝓕 (g n) (u⁻¹ • w)).re))
    (g:=fun n => samples s t (fun x => g n (u • x))) ?_ ?_
    (fun n => crop_scaled h h₀ hv ht hk hu (hg n) hp)
  · exact tendsto_const_nhds.mul (tendsto_finsetSum K fun w _ =>
      tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (h₂ _)))
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum t fun x _ =>
    (Complex.continuous_re.tendsto _).comp (h₁ _)

#print axioms both_limits
#print axioms crop_limit
end Sharpness.Packing.Periodic.Dilation
