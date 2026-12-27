import Sharpness.LargeGamma
import Sharpness.LargeProfile

/-! Mellin reflection for a radial Schwartz function with Fourier eigenvalue −1.
The open strip needs only boundedness of the profile near zero. -/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Mellin
open MeasureTheory Asymptotics Set Packing
open scoped Real SchwartzMap FourierTransform
variable {k : ℕ}

theorem ray_mellin_convergent (g : 𝓢(Space (2*k), ℂ)) {e : Space (2*k)} (he : ‖e‖ = 1)
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun r : ℝ => g (r • e)) s := by
  obtain ⟨n,hn⟩ := exists_nat_gt s.re
  refine mellinConvergent_of_isBigO_rpow
    ((profile_continuous g e).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (profile_decay g he n) hn ?_ hs
  obtain ⟨C,_,hC⟩ := g.decay 0 0
  rw [isBigO_iff]
  refine ⟨C,Filter.Eventually.of_forall fun t => ?_⟩
  simpa using hC (t • e)

theorem radial_gamma_reflect (g : 𝓢(Space (2*k), ℂ)) (e : Space (2*k))
    (he : ‖e‖ = 1) (hr : Function.IsRadial (g : Space (2*k) → ℂ)) (hg : 𝓕 g = -g)
    {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1) :
    Complex.Gamma (k*(1-z)) * mellin (fun r : ℝ => g (r • e)) (2*k*z) =
      -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z) *
        mellin (fun r : ℝ => g (r • e)) (2*k*(1-z)) := by
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    subst k
    have hzero : e = 0 := PiLp.ext (fun i => Fin.elim0 i)
    simp [hzero] at he
  exact gamma_reflect hk _ (fun _ hs => ray_mellin_convergent g he hs)
    (fun _ ht => phi_identity hk g e he hr hg ht) hz hz'

#print axioms ray_mellin_convergent
#print axioms radial_gamma_reflect

end Sharpness.Mellin
