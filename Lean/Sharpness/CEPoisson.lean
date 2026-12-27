import Sharpness.CECharacters
import Sharpness.CEVanishing
import Sharpness.CEExtension

/-! A pointwise Poisson summation theorem for integral lattices of covolume one. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Sharpness.Packing
open MeasureTheory Module ZSpan
open scoped ComplexConjugate FourierTransform
variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem unique_series (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    {F : Set (Space d)} (hF : IsAddFundamentalDomain L F volume) (hb : Bornology.IsBounded F)
    {g : Space d → ℂ} (hg : Continuous g)
    (hp : ∀ i : L, ∀ x : Space d, g ((i:Space d)+x) = g x)
    (hz : ∀ i : L, (∫ x in F, g x * phase i x) = 0) : g = 0 := by
  let _ := tor_compact L
  obtain ⟨G,hG⟩ := descends L g hg hp
  apply periodic_vanishing L hF hb hg hp
  have h : ∀ i, (∫ x in F, g x * character L hi i (project L x)) = 0 := by
    intro i
    simp only [character_eval,hz]
  have he := integral_of_span (project L).continuous hb hg _ (character_density L hi hv) h (star G)
  simpa only [ContinuousMap.star_apply,hG,Complex.star_def] using he

theorem poisson_series (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    {g : Space d → ℂ} (hg : Integrable g)
    (hc : Continuous (fun x => ∑' i : L, g ((i:Space d)+x)))
    (hp : ∀ j : L, ∀ x : Space d, (∑' i : L, g ((i:Space d)+((j:Space d)+x))) =
      ∑' i : L, g ((i:Space d)+x))
    (hs : Summable (fun i : L => 𝓕 g (i:Space d))) (x : Space d) :
    (∑' i : L, g ((i:Space d)+x)) =
      ∑' i : L, 𝓕 g (i:Space d) * phase (-(i:Space d)) x := by
  let b := Module.Free.chooseBasis ℤ L
  let F := fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  have hb : Bornology.IsBounded F := fundamentalDomain_isBounded _
  let c := fun i : L => 𝓕 g (i:Space d)
  let A := fun x => ∑' i : L, g ((i:Space d)+x)
  let B := fun x => ∑' i : L, c i * phase (-(i:Space d)) x
  have hB : Continuous B := synthesis_continuous L c hs
  suffices A - B = 0 from congrFun (sub_eq_zero.mp this) x
  refine unique_series L hi hv hF hb (hc.sub hB) ?_ ?_
  · intro j z
    exact congrArg₂ (· - ·) (hp j z) (synthesis_periodic L hi c j z)
  intro i
  have hz : Continuous (phase (i:Space d)) := by unfold phase; fun_prop
  have ia : Integrable (fun t => A t * phase i t) (volume.restrict F) := ((hc.mul hz).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    (show F ⊆ closure F from subset_closure)
  have ib : Integrable (fun t => B t * phase i t) (volume.restrict F) := ((hB.mul hz).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    (show F ⊆ closure F from subset_closure)
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub ia ib]
  exact sub_eq_zero.mpr ((unfold_phase L hi i hF hg).trans (orthogonality L hi hv i F hF c hs).symm)

#print axioms unique_series
#print axioms poisson_series

end Sharpness.Packing
