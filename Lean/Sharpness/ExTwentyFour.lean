import Sharpness.ExGolay
import Sharpness.ExLeechMinimum
import Sharpness.ExVolume

/-! The explicit Golay construction gives an even unimodular lattice of minimum 2. -/

set_option autoImplicit false
namespace Sharpness.Packing
open Leech

theorem leech_attained : ∃ x ∈ normalized Golay.C, ‖x‖ = 2 :=
  normalized_exact Golay.code

theorem leech_lattice : EvenCertificate 24 2 := by
  have := Leech.normalized_lattice Golay.code
  exact certificate Golay.code (volume_one Golay.code Golay.index)

#print axioms leech_attained
#print axioms leech_lattice

end Sharpness.Packing
