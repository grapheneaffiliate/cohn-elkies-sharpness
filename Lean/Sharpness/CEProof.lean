import Sharpness.CEWindow
import Sharpness.CEEnergy

/-! The unrestricted sphere packing comparison in center density. -/

set_option autoImplicit false
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass

theorem positive_energy {d : ℕ} {r : ℝ} {f : 𝓢(Space d, ℂ)} (hf : Feasible f r) :
    PositiveEnergy f := energy d r hf

theorem comparison (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) : Comparison d r :=
  comparison_of_energy hd hr (fun _ hf => positive_energy hf)

theorem cohn_elkies (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    density d r ≤ ENNReal.ofReal (LP d r) :=
  upper_bound (comparison d hd r hr) (Ratios_nonempty _ hr)

theorem density_finite (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    density d r ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cohn_elkies d hd r hr)

#print axioms positive_energy
#print axioms comparison
#print axioms cohn_elkies
#print axioms density_finite

end Sharpness.Packing
