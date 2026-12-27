import Signatures
import SpherePacking.Dim8.MagicFunction.g.Basic
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.Defs
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.RealValued
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.TheoremG1

/-! Instantiate the interface directly from the ported sphere-packing proofs. -/
set_option autoImplicit false
namespace Sharpness.Packing.MagicBridge

theorem raw_eight_alone : RawTest 8 (Real.sqrt 2) :=
  from_g _root_.g MagicFunction.g.CohnElkies.gRadial
    MagicFunction.g.CohnElkies.g_apply_eq_gRadial_norm_sq
    MagicFunction.g.CohnElkies.g_real
    MagicFunction.g.CohnElkies.g_real_fourier
    _root_.g_zero _root_.fourier_g_zero
    MagicFunction.g.CohnElkies.g_cohnElkies₁
    MagicFunction.g.CohnElkies.g_cohnElkies₂

#print axioms raw_eight_alone
end Sharpness.Packing.MagicBridge
