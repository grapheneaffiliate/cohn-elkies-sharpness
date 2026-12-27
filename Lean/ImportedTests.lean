import Signatures
import SpherePacking.Dim8.MagicFunction.g.Basic
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.Defs
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.RealValued
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.TheoremG1
import SpherePacking.Dim24.MagicFunction.A.DefsAux.Prelude
import SpherePacking.Dim24.MagicFunction.B.Defs.PsiExtensions
import SpherePacking.Dim24.MagicFunction.F.Defs
import SpherePacking.Dim24.MagicFunction.F.Laplace.Apply
import SpherePacking.Dim24.MagicFunction.F.RealValued
import SpherePacking.Dim24.MagicFunction.F.Zero
import SpherePacking.Dim24.MagicFunction.F.Sign.SignConditions

/-! Instantiate the interface directly from the ported sphere-packing proofs. -/
set_option autoImplicit false
namespace Sharpness.Packing.MagicBridge

theorem raw_eight : RawTest 8 (Real.sqrt 2) :=
  from_g _root_.g MagicFunction.g.CohnElkies.gRadial
    MagicFunction.g.CohnElkies.g_apply_eq_gRadial_norm_sq
    MagicFunction.g.CohnElkies.g_real
    MagicFunction.g.CohnElkies.g_real_fourier
    _root_.g_zero _root_.fourier_g_zero
    MagicFunction.g.CohnElkies.g_cohnElkies₁
    MagicFunction.g.CohnElkies.g_cohnElkies₂

theorem raw_twenty_four : RawTest 24 2 :=
  from_f SpherePacking.Dim24.f SpherePacking.Dim24.aProfile SpherePacking.Dim24.bProfile
    SpherePacking.Dim24.LaplaceTmp.LaplaceApply.f_apply
    SpherePacking.Dim24.f_real
    SpherePacking.Dim24.f_real_fourier
    SpherePacking.Dim24.f_zero SpherePacking.Dim24.fourier_f_zero
    SpherePacking.Dim24.f_cohnElkies₁
    SpherePacking.Dim24.f_cohnElkies₂

#print axioms raw_eight
#print axioms raw_twenty_four
end Sharpness.Packing.MagicBridge
