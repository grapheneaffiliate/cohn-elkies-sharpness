import Sharpness.ThetaCountsBase

/-! The three four-dimensional theta series, in q = exp(π i z). -/
set_option autoImplicit false
noncomputable section
namespace Sharpness.ThetaGaussian
open ThetaFour

def term (b : Bool) (z : ℂ) (x : Z4) : ℂ :=
  Complex.exp (Real.pi * Complex.I * z * blockWeight b x)

def A (z : ℂ) : ℂ := ∑' x, term false z x
def B (z : ℂ) : ℂ := ∑' x, (blockSign true x : ℂ) * term false z x
def C (z : ℂ) : ℂ := ∑' x, term true z x

#print axioms A
#print axioms B
#print axioms C
end Sharpness.ThetaGaussian
