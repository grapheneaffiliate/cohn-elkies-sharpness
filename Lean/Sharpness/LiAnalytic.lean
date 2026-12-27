import Sharpness.ExPoisson
import Sharpness.CEScale
/-!
# From a finite weighted translation sum to a Euclidean lower bound

The test function is arbitrary in the radial Schwartz class. The origin term is
isolated on both sides of shifted Poisson summation. No optimizer is assumed.
-/

open MeasureTheory Module ZSpan
open scoped SchwartzMap FourierTransform RealInnerProductSpace Real
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Sharpness.Packing.Li
open HalfMass
variable {d : ℕ} {α : Type} [Fintype α]
variable (L : Submodule ℤ (Space d)) [DiscreteTopology L]

private def packet (f : 𝓢(Space d, ℂ)) (x : Space d) : ℝ :=
  (∑' z : L, f ((z:Space d)+x)).re

private theorem physical (f : 𝓢(Space d, ℂ)) (x : Space d) :
    HasSum (fun z : L => (f ((z:Space d)+x)).re) (packet L f x) := by
  obtain ⟨M,hM,h⟩ := schwartz_lattice_majorant L f ‖x‖
  have hf : Summable (fun z : L => f ((z:Space d)+x)) :=
    Summable.of_norm_bounded hM (fun z => h z x (by simp))
  exact Complex.hasSum_re hf.hasSum

variable [IsZLattice ℝ L]

private theorem spectral (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    {r : ℝ} {f : 𝓢(Space d, ℂ)} (hf : Feasible f r) (x : Space d) :
    HasSum (fun z : L => (𝓕 f (z:Space d)).re * Real.cos (2*π*⟪(z:Space d),x⟫))
      (packet L f x) := by
  have hs : Summable (fun z : L => 𝓕 f (z:Space d) * phase (-(z:Space d)) x) := by
    refine Summable.of_norm_bounded (schwartz_lattice_summable L (𝓕 f)).norm ?_
    intro z
    simp [phase,Complex.norm_exp]
  rw [packet,schwartz_poisson_shift L hi hv]
  convert Complex.hasSum_re hs.hasSum using 1
  funext z
  simp only [Complex.mul_re,hf.realHat,zero_mul,sub_zero,phase,Complex.exp_ofReal_mul_I_re,
    inner_neg_left,neg_mul,mul_neg,neg_neg]

theorem shifted_bound (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (x : α → Space d) (w : α → ℝ) (a : α) {r : ℝ} (hr : 0 < r)
    (hx : x a = 0) (hw : ∀ i, 0 ≤ w i) (ha : 0 < w a)
    (support : ∀ i, ∀ z : L, i ≠ a ∨ z ≠ 0 → r ≤ ‖(z:Space d) + x i‖)
    (frequencies : ∀ z : L, 0 ≤ ∑ i, w i * Real.cos (2*π*⟪(z:Space d),x i⟫)) :
    (∑ i, w i) / w a ≤ LP d r := by
  classical
  apply le_csInf (Ratios_nonempty _ hr)
  rintro _ ⟨f,hf,rfl⟩
  have hphys : (∑ i, w i * packet L f (x i)) ≤ w a * (f 0).re := by
    have hs : HasSum (fun z : L => ∑ i, w i * (f ((z:Space d) + x i)).re)
        (∑ i, w i * packet L f (x i)) :=
      hasSum_sum (f := fun i (z:L) => w i * (f ((z:Space d) + x i)).re)
        (fun i _ => (physical L f (x i)).mul_left (w i))
    have h := sum_le_hasSum ({0} : Finset L) (by
      intro z hz
      apply neg_nonneg.mpr
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
        (hf.tail _ (support i z (Or.inr (by simpa using hz))))) hs.neg
    rw [Finset.sum_singleton, neg_le_neg_iff] at h
    apply h.trans
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hrest : ∑ i ∈ Finset.univ.erase a, w i *
        (f (((0:L):Space d) + x i)).re ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hmem
      exact mul_nonpos_of_nonneg_of_nonpos (hw i)
        (hf.tail _ (support i 0 (Or.inl (Finset.mem_erase.mp hmem).1)))
    simpa [hx] using add_le_of_nonpos_right (a := w a * (f (((0:L):Space d)+x a)).re) hrest
  have hspec : (𝓕 f 0).re * (∑ i, w i) ≤ ∑ i, w i * packet L f (x i) := by
    have hs : HasSum (fun z : L =>
        (𝓕 f (z:Space d)).re * (∑ i, w i * Real.cos (2*π*⟪(z:Space d),x i⟫)))
        (∑ i, w i * packet L f (x i)) := by
      have H := hasSum_sum (s := Finset.univ)
        (f := fun i (z:L) => w i * ((𝓕 f (z:Space d)).re * Real.cos (2*π*⟪(z:Space d),x i⟫)))
        (a := fun i => w i * packet L f (x i))
        (fun i _ => (spectral L hi hv hf (x i)).mul_left (w i))
      convert H using 1
      funext z
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    have h := sum_le_hasSum ({0} : Finset L)
      (fun z _ => mul_nonneg (hf.nonneg _) (frequencies z)) hs
    simpa using h
  rw [div_le_div_iff₀ ha hf.pos,mul_comm _ (𝓕 f 0).re,mul_comm _ (w a)]
  exact hspec.trans hphys

#print axioms shifted_bound

end Sharpness.Packing.Li
