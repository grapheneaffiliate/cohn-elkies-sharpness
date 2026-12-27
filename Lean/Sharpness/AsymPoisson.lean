import Sharpness.Asym

/-!
# Signed combinations of shifted and scaled integral lattices

Pairing opposite Fourier frequencies removes their imaginary phases even
for complex radial test functions. The two shell maps can differ and a
single formula can use distinct dilations in its component sums.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Function MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace Real
noncomputable section
namespace Sharpness.Packing.Asym
open HalfMass
variable {d : ℕ} {p q : ℕ → Space d}
variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

private theorem symmetric_poisson (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (x : Space d) (f : 𝓢(Space d, ℂ)) (hf : IsRadial (f : Space d → ℂ)) :
    ∃ t : ℝ, HasSum (fun z : L => (f ((z:Space d)+x)).re) t ∧
      HasSum (fun z : L => Real.cos (2*π*⟪(z:Space d),x⟫) * (𝓕 f (z:Space d)).re) t := by
  obtain ⟨M,hM,h⟩ := schwartz_lattice_majorant L f ‖x‖
  have hsum : Summable (fun z : L => f ((z:Space d)+x)) :=
    Summable.of_norm_bounded hM (fun z => h z x (by simp))
  refine ⟨_,Complex.hasSum_re hsum.hasSum,?_⟩
  rw [schwartz_poisson_shift L hi hv]
  have hs : Summable (fun z : L => 𝓕 f (z:Space d) * phase (-(z:Space d)) x) := by
    refine Summable.of_norm_bounded (schwartz_lattice_summable L (𝓕 f)).norm ?_
    intro z
    simp [phase,Complex.norm_exp]
  have hh : IsRadial ((𝓕 f : 𝓢(Space d, ℂ)) : Space d → ℂ) := by
    rw [SchwartzMap.fourier_coe]
    exact radial_fourier hf
  have hs' := Complex.hasSum_re hs.hasSum
  have he := (hs'.add ((Equiv.neg L).hasSum_iff.mpr hs')).mul_left (1/2 : ℝ)
  rw [show ∀ t : ℝ, 1/2 * (t+t) = t by intro; ring] at he
  refine he.congr_fun ?_
  intro z
  simp only [Function.comp_apply, Equiv.neg_apply, Submodule.coe_neg, neg_neg,
    radial_even hh, Complex.mul_re,phase,Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    inner_neg_left,neg_mul,mul_neg,Real.cos_neg,Real.sin_neg]
  ring

/-- The frequency-side weight includes the full Jacobian of dilation. -/
def frequency (u : ℝ) (x : Space d) (z : L) : ℝ :=
  (u^d)⁻¹ * Real.cos (2*π*⟪(z:Space d), x⟫)

theorem shifted_formula (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (x : Space d) {u : ℝ} (hu : 0 < u) (m n : L → ℕ)
    (hm : ∀ z : L, ‖u • ((z:Space d)+x)‖^2 = ‖p (m z)‖^2)
    (hn : ∀ z : L, ‖u⁻¹ • (z:Space d)‖^2 = ‖q (n z)‖^2) :
    Formula (mass m (fun _ => 1)) (mass n (frequency L u x)) p q := by
  refine regroup hm hn ?_
  intro f hf
  let g : 𝓢(Space d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale hu) f
  have hg (y : Space d) : g y = f (u • y) := rfl
  have hg' : IsRadial (g : Space d → ℂ) := by
    intro a b hab
    rw [hg,hg]
    apply hf
    change ‖a‖ = ‖b‖ at hab
    change ‖u • a‖ = ‖u • b‖
    rw [norm_smul,norm_smul,hab]
  have hh (y : Space d) : 𝓕 g y = (u^d)⁻¹ • 𝓕 f (u⁻¹ • y) := by
    have h := rescale f hu y
    rw [show Module.finrank ℝ (Space d) = d by simp [Space]] at h
    exact h
  obtain ⟨t,hp,hq⟩ := symmetric_poisson L hi hv x g hg'
  refine ⟨t,?_,hq.congr_fun ?_⟩
  · simpa only [one_mul,hg] using hp
  · intro z
    rw [hh,Complex.smul_re,smul_eq_mul,frequency]
    ring

/-- The same lattice can be used repeatedly with signed weights, arbitrary
shifts, and different dilations. Signs are tested after shell aggregation. -/
theorem shifted_linear (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    {α : Type*} (s : Finset α) (w : α → ℝ) (x : α → Space d) (u : α → ℝ)
    (hu : ∀ i ∈ s, 0 < u i) (m n : α → L → ℕ)
    (hm : ∀ i ∈ s, ∀ z : L, ‖u i • ((z:Space d)+x i)‖^2 = ‖p (m i z)‖^2)
    (hn : ∀ i ∈ s, ∀ z : L, ‖(u i)⁻¹ • (z:Space d)‖^2 = ‖q (n i z)‖^2) :
    Formula (fun k => ∑ i ∈ s, w i * mass (m i) (fun _ => 1) k)
      (fun k => ∑ i ∈ s, w i * mass (n i) (frequency L (u i) (x i)) k) p q :=
  linear s w _ _ (fun i h => shifted_formula L hi hv (x i) (hu i h) (m i) (n i)
    (hm i h) (hn i h))

#print axioms shifted_formula
#print axioms shifted_linear
end Sharpness.Packing.Asym
