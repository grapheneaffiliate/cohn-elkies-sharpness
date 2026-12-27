import Sharpness.Theta32Profile
import Sharpness.ThetaBox16

/-! Strict LP obstruction at the dimension 32 lattice cutoff.
The raw shell counts and every polynomial entry are checked in Lean. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Sharpness.Packing.Asym
open ThetaFour Tables
namespace D32

theorem raw : Fits 16 (PowerSeries.mk rawCount) rT := by
  intro j hj
  rw [PowerSeries.coeff_mk]
  exact raw16 j hj

theorem prefix_ok : Prefix 2 4 p P 16320 3617 2 := by
  refine ⟨by decide,by decide,by decide,symm,parity,rfl,?_,prefix_link raw,
    by decide,by decide,bern_check,budget_check,by norm_num,low_check⟩
  intro j hj hu
  rw [show j = 1 by omega]
  rfl

def certificate : ThetaCertificate 32 where
  n := 4
  dim := rfl
  a := 16320
  b := 3617
  p := p
  P := P
  c := 2
  w := w
  first := 68295061205356303104
  second := 68295061205356303360
  H := 18907
  K := 19551
  base := prefix_ok
  left := left
  right := right
  larger := by norm_num

theorem strict : 1 < LP 32 (radius 32) := certificate.strict

theorem no_energy : ¬ SmallEnergy 32 (unitRadius 32) := by
  intro hs
  exact strict.not_ge (range_of_energy (by decide) hs (by decide) (by decide)).2.2.2

theorem no_patches : ¬ Patches 32 (unitRadius 32) := fun h =>
  no_energy ((patches_iff_energy (d:=32) (by decide)).mp h)

end D32

theorem classification_from_40 (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (geom : 5 ≤ d → d ≠ 8 → d ≠ 24 → density d (unitRadius d) = 1 →
      SmallEnergy d (unitRadius d))
    (finite : 8 ∣ d → 40 ≤ d → d ≤ 992 → Nonempty (ThetaCertificate d))
    (tests : d = 8 ∨ d = 24 → ApproachingTests d) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  apply classification_via_prefix d hd r hr low geom _ tests
  intro h₁ h₂ h₃
  by_cases hd₃₂ : d = 32
  · subst d
    exact ⟨D32.certificate⟩
  exact finite h₁ (by omega) h₃

#print axioms D32.raw
#print axioms D32.prefix_ok
#print axioms D32.strict
#print axioms D32.no_energy
#print axioms D32.no_patches
#print axioms classification_from_40
end Sharpness.Packing.Asym
