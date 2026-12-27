import Sharpness.MirrorBoundary
import Sharpness.MirrorInversion
import Sharpness.Feasibility

/-! A uniform exclusion at the even unimodular cutoff, by two reflections and cancellation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped FourierTransform SchwartzMap Real
noncomputable section
namespace Sharpness.Mellin.Mirror
open Packing

theorem profile_strict {k : ℕ} (hk : 20 ≤ k) (f : ℝ → ℂ) (hf : Continuous f)
    (hc : ∀ s : ℂ, 0 ≤ s.re → MellinConvergent f s)
    (hd : ∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (mellin f) s)
    (hb : ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2*k → ‖mellin f s‖ ≤ C)
    (hΦ : ∀ t : ℝ, 0 < t → phi k f t = -((t:ℂ)^k)⁻¹ * phi k f (1/t))
    (hN : 0 < ∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ)*‖f r‖)
    {R : ℝ} (hR : 0 < R) {A : ℝ} (hA : 0 < A)
    (hs : Shape k A) (hv : Scale k (π*R^2/k) A) :
    (∫ r in Ioo (0:ℝ) R, r^(2*k-1:ℕ)*‖f r‖) <
      (∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ)*‖f r‖)/2 := by
  have hk' : 0 < k := by omega
  have hm : Continuous (fun y : ℝ => mellin f (↑(k:ℝ) + y * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hd _ (show 0 ≤ (↑(k:ℝ) + y * Complex.I).re by simp)).continuousAt.comp
      (f := fun y : ℝ => ↑(k:ℝ) + y * Complex.I) (by fun_prop)
  obtain ⟨hD,hB,h1⟩ := scaled_upper hk' hR hc hd hb hN
  let S := Real.sqrt (9*(2*k:ℝ)/100)
  have hS : 0 < S := by unfold S;positivity
  have hS' : S^2 = 9*(2*k:ℝ)/100 := Real.sq_sqrt (by positivity)
  have he := fun z hz hu => gamma_reflect hk' f (fun s hs => hc s hs.le) hΦ (z:=z) hz hu
  have hS1 := (scaled_upper hk' hS hc hd hb hN).2.2
  have h0 := rescale hk' hR hN hS hS' (scaled_lower hk' hS hS' hN hd he hS1)
  exact mass_of_bound hA hk' hR hN hf (hc _ (by simp)) hm (fun z hz =>
    pointwise hk (by positivity) hA hs hv _ hD hB (center_zero hk' he) h0 h1 hz)

theorem strict_even {k : ℕ} (hk : 20 ≤ k) {R : ℝ} (hR : 0 < R)
    {A : ℝ} (hA : 0 < A)
    (hs : Shape k A) (hv : Scale k (π*R^2/k) A) : HalfMass.Strict (Space (2*k)) R := by
  intro g hr _ hne hg hz
  have hk' : 0 < k := by omega
  let e := EuclideanSpace.basisFun (Fin (2*k)) ℝ ⟨0,by omega⟩
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨C,hC,hfull,hball⟩ := polar_norm hk' g e he hr
  have hnorm : 0 < ∫ x, ‖g x‖ := by
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hne
    exact integral_pos_of_integrable_nonneg_ne_zero (x := x) g.continuous.norm
      g.integrable.norm (fun x => norm_nonneg _) (norm_ne_zero_iff.mpr hx)
  rw [hfull] at hnorm
  have hN := pos_of_mul_pos_right hnorm hC.le
  have h := profile_strict hk _ (profile_continuous g e)
    (fun _ hs => profile_convergent hk' he hz hs)
    (fun _ hs => profile_differentiable hk' he hz hs)
    (profile_bounded hk' he hz) (fun _ ht => phi_identity hk' g e he hr hg ht)
    hN hR hA hs hv
  rw [hball,hfull,mul_div_assoc]
  exact mul_lt_mul_of_pos_left h hC

#print axioms profile_strict
#print axioms strict_even

/-- Every multiple of eight in [40,992] except 48 and 72 has strict LP excess at
the greatest permitted minimum of an even unimodular lattice. -/
theorem strict_at_cutoff {d : ℕ} (h8 : 8 ∣ d) (h₁ : 40 ≤ d) (h₂ : d ≤ 992)
    (h48 : d ≠ 48) (h72 : d ≠ 72) : 1 < LP d (radius d) := by
  obtain ⟨n,rfl⟩ := h8
  let R := Real.sqrt (2*((n/3+1:ℕ):ℝ)*(10001/10000))
  have hR : 0 < R := by unfold R;positivity
  have hR2 : R^2 = 2*((n/3+1:ℕ):ℝ)*(10001/10000) := Real.sq_sqrt (by positivity)
  obtain ⟨A,hA,hs,hv⟩ := data (n:=n) (by omega) (by omega) (by omega) (by omega) hR2
  have hstrict : HalfMass.Strict (Space (8*n)) R := by
    rw [show 8*n = 2*(4*n) by omega]
    exact strict_even (by omega) hR hA hs hv
  have hlt : radius (8*n) < R := by
    have h : radius (8*n)^2 < R^2 := by
      rw [radius_sq,hR2,show 8*n/24 = n/3 by omega]
      have hp : (0:ℝ) < ((n/3+1:ℕ):ℝ) := by positivity
      linarith
    nlinarith [radius_pos (8*n)]
  have hd : 0 < Module.finrank ℝ (Space (8*n)) := by simpa [Space] using (show 0 < 8*n by omega)
  apply lt_of_lt_of_le _ (HalfMass.bound hd hR (radius_pos _) hstrict
    (HalfMass.Ratios_nonempty _ (radius_pos (8*n))))
  exact one_lt_pow₀ ((one_lt_div (radius_pos _)).mpr hlt) hd.ne'

theorem witness96 : 1 < LP 96 (radius 96) :=
  strict_at_cutoff (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms strict_at_cutoff
#print axioms witness96
end Sharpness.Mellin.Mirror
