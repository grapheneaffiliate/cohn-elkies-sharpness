import Sharpness.CEPoisson
import Sharpness.CEGaussian
import Sharpness.CEHull

/-! Dimension divisibility from one normalized packing with even squared distances. -/
set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open MeasureTheory ThetaPhase
open scoped FourierTransform
variable {d : ℕ}

theorem gaussian_poisson (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1) :
    GaussianPoisson ((↑) : L → Space d) := by
  intro b hb
  have H := poisson_series L hi hv (gaussian_integrable d b hb)
    (gaussian_periodization_continuous L b hb) (gaussian_periodization_periodic L b)
    (gaussian_fourier_summable L b hb) 0
  have ht := (gaussian_summable L b hb).hasSum
  simp only [add_zero,phase,inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one] at H
  rwa [H] at ht

theorem grid_poisson {r : ℝ} {S : Set (Space d)} (hd : 0 < d) (hr : 0 < r)
    (hs : Separated r S) (he : ENNReal.ofReal (1 / Real.sqrt 2) < upper S) (hp : LP d r = 1)
    (hg : SquaredGrid 2 S) : GaussianPoisson ((↑) : hullZ S → Space d) := by
  obtain ⟨_,_,hi,hv,_⟩ := grid_structure hd hr hs he hp hg
  exact gaussian_poisson _ hi hv

theorem grid_eight {r : ℝ} {S : Set (Space d)} (hd : 0 < d) (hr : 0 < r)
    (hs : Separated r S) (he : ENNReal.ofReal (1 / Real.sqrt 2) < upper S) (hp : LP d r = 1)
    (hg : SquaredGrid 2 S) : 8 ∣ d := by
  have h := eight_dvd_of_poisson ((↑) : hullZ S → Space d) (fun i => hullZ_even hg i.property)
    (grid_poisson hd hr hs he hp hg)
  simpa [Space] using h

#print axioms gaussian_poisson
#print axioms grid_poisson
#print axioms grid_eight

end Sharpness.Packing
