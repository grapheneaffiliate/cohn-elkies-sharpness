import Sharpness.Profiles
import Sharpness.Canonical

/-!
# Sharp uniform zero-density inequality for actual radial Fourier pairs

The input consists of a continuous radial function and pointwise
Gaussian bounds for it and its Fourier transform. Both integrability
conditions are consequences. The densities use the positive zeros,
with multiplicities, of the canonical entire squared-radius profiles.
-/

set_option autoImplicit false
open Function Real MeasureTheory
open scoped FourierTransform

namespace Sharpness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The finite-rate hypotheses can start with any positive bounds.
The estimates are for pointwise values, not for equivalence classes. -/
structure FourierData (f : V → ℂ) (e : V) (k l : ℝ) : Prop where
  unit : ‖e‖ = 1
  cont : Continuous f
  radial : IsRadial f
  first : 0 < k
  second : 0 < l
  left : GaussianDecay f k
  right : GaussianDecay (𝓕 f) l

/-- Both profiles agree with the original functions at every point,
including the origin. Their decay rates are the radial Gaussian
rates because the squared norm ranges over the entire positive ray. -/
structure ProfileData (f : V → ℂ) (F J : ℂ → ℂ) (k l : ℝ) : Prop where
  left : IsProfile f F
  right : IsProfile (𝓕 f) J
  entireF : Differentiable ℂ F
  entireJ : Differentiable ℂ J
  rateF : Decays F k
  rateJ : Decays J l
  growthF : FromPartner F J
  growthJ : FromPartner J F

variable {f : V → ℂ} {e : V} {k l : ℝ}

theorem FourierData.profiles (h : FourierData f e k l) :
    ProfileData f (transformProfile (𝓕 f) e) (transformProfile f e) k l := by
  have hi := h.left.integrable h.first h.cont
  have hc := continuous_fourier hi
  have hj := h.right.integrable h.second hc
  have hf := inversion_profile h.unit h.cont h.radial hi hj
  have hg := transformProfile_eval h.unit h.radial
  exact ⟨hf, hg,
    transformProfile_entire h.unit hc (radial_fourier h.radial) h.second h.right,
    transformProfile_entire h.unit h.cont h.radial h.first h.left,
    (hf.decay_iff h.unit k).mp h.left, (hg.decay_iff h.unit l).mp h.right,
    transform_growth h.unit hg, transform_growth h.unit hf⟩

/-- The sharp bound at the actual suprema. Positivity of the lower
density on each side is the only assumption on the zero sets. -/
theorem radial_density (h : FourierData f e k l) {α β : ℝ}
    (ha : 0 < α) (hb : 0 < β)
    (zf : LowerDensity (transformProfile (𝓕 f) e) α)
    (zj : LowerDensity (transformProfile f e) β) :
    let F := transformProfile (𝓕 f) e
    let J := transformProfile f e
    0 < bestRate F ∧ 0 < bestRate J ∧
    HasRate F (bestRate F) ∧ HasRate J (bestRate J) ∧
    0 < uniformDensity F ∧ 0 < uniformDensity J ∧
    IsGreatest {t : ℝ | LowerDensity F t} (uniformDensity F) ∧
    IsGreatest {t : ℝ | LowerDensity J t} (uniformDensity J) ∧
    bestRate F * bestRate J / π ^ 2 + uniformDensity F * uniformDensity J ≤ 1 := by
  have p := h.profiles
  exact optimal_profiles p.entireF p.entireJ p.growthF p.growthJ h.first h.second
    ha hb p.rateF p.rateJ zf zj

/-- A version at any given strictly positive decay and density bounds. -/
theorem radial_bound (h : FourierData f e k l) {α β : ℝ}
    (ha : 0 < α) (hb : 0 < β)
    (zf : LowerDensity (transformProfile (𝓕 f) e) α)
    (zj : LowerDensity (transformProfile f e) β) :
    k * l / π ^ 2 + α * β ≤ 1 := by
  have p := h.profiles
  exact profile_bound p.entireF p.entireJ p.growthF p.growthJ h.first h.second
    ha hb p.rateF p.rateJ zf zj

theorem radial_mesh (h : FourierData f e k l) (hn : ∃ x, f x ≠ 0)
    {A B : ℝ} {u v : ℕ → ℝ} (ha : 0 < A) (hb : 0 < B) (mu : Mesh u A) (mv : Mesh v B)
    (hf : ∀ i, transformProfile (𝓕 f) e (u i) = 0 ∧
      deriv (transformProfile (𝓕 f) e) (u i) = 0)
    (hj : ∀ i, transformProfile f e (v i) = 0 ∧ deriv (transformProfile f e) (v i) = 0) :
    4 < A * B := by
  have p := h.profiles
  have hn₁ : ∃ z, transformProfile (𝓕 f) e z ≠ 0 := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨_, (p.left x).trans_ne hx⟩
  have hn₂ : ∃ z, transformProfile f e z ≠ 0 := by
    by_contra! hz
    have he : 𝓕 f = (fun _ => 0) := funext fun x => (p.right x).symm.trans (hz _)
    obtain ⟨z, hne⟩ := hn₁
    apply hne
    simp [he, transformProfile, descend, fourierLine, integrand]
  exact positive_rate_mesh p.entireF p.entireJ p.growthF p.growthJ h.first h.second
    ha hb p.rateF p.rateJ hn₁ hn₂ mu mv hf hj

end Sharpness

#print axioms Sharpness.FourierData.profiles
#print axioms Sharpness.radial_density
#print axioms Sharpness.radial_bound
#print axioms Sharpness.radial_mesh
