import PerCoeff

/-! Pointwise Poisson summation for arbitrary pairs of reciprocal lattices. -/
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

open ZSpan
variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem series_unique{F : Set (Space d)} (hF : IsAddFundamentalDomain L F volume) (hb : Bornology.IsBounded F)
    {g : Space d → ℂ} (hg : Continuous g)
    (hp : ∀ i : L, ∀ x : Space d, g ((i:Space d)+x) = g x)
    (hz : ∀ i : dual L, (∫ x in F, g x * phase i x) = 0) : g = 0 := by
  let _ := tor_compact L
  obtain ⟨G,hG⟩ := descends L g hg hp
  apply periodic_vanishing L hF hb hg hp
  have h : ∀ i, (∫ x in F, g x * frequency L i (project L x)) = 0 := by
    intro i
    simp only [frequency_eval,hz]
  have he := integral_of_span (project L).continuous hb hg _ (frequency_density L) h (star G)
  simpa only [ContinuousMap.star_apply,hG,Complex.star_def] using he

theorem poisson
    {g : Space d → ℂ} (hg : Integrable g)
    (hc : Continuous (fun x => ∑' i : L, g ((i:Space d)+x)))
    (hs : Summable (fun i : dual L => 𝓕 g (i:Space d))) (x : Space d) :
    (ZLattice.covolume L volume : ℂ) * (∑' i : L, g ((i:Space d)+x)) =
      ∑' i : dual L, 𝓕 g (i:Space d) * phase (-(i:Space d)) x := by
  let b := Module.Free.chooseBasis ℤ L
  let F := fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  have hb : Bornology.IsBounded F := fundamentalDomain_isBounded _
  let c := fun i : dual L => 𝓕 g (i:Space d)
  let V := (ZLattice.covolume L volume : ℂ)
  let A := fun x => V * (∑' i : L, g ((i:Space d)+x))
  have hA : Continuous A := continuous_const.mul hc
  let B := fun x => ∑' i : dual L, c i * phase (-(i:Space d)) x
  have hB : Continuous B := synthesis_continuous (dual L) c hs
  suffices A - B = 0 from congrFun (sub_eq_zero.mp this) x
  refine series_unique L hF hb (hA.sub hB) ?_ ?_
  · intro j z
    have hp : A ((j:Space d)+z) = A z := by
      have he := (Equiv.addRight j).tsum_eq (fun i : L => g ((i:Space d)+z))
      simp only [Equiv.coe_addRight,Submodule.coe_add,add_assoc] at he
      exact congrArg (V * ·) he
    exact congrArg₂ (· - ·) hp (synthesis_moves L c j z)
  intro i
  have hz : Continuous (phase (i:Space d)) := by unfold phase; fun_prop
  have ia : Integrable (fun t => A t * phase i t) (volume.restrict F) := ((hA.mul hz).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    (show F ⊆ closure F from subset_closure)
  have ib : Integrable (fun t => B t * phase i t) (volume.restrict F) := ((hB.mul hz).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    (show F ⊆ closure F from subset_closure)
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub ia ib]
  rw [sub_eq_zero,recover_frequency L i F hF c hs]
  unfold A
  simp only [mul_assoc]
  rw [integral_const_mul,unfold_phase_dual L i (fun j => dual_pair i.property j.property) hF hg]

#print axioms poisson
end Sharpness.Packing.Periodic
