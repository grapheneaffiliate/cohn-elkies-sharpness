import BlkJet

/-! Sum the exact residual estimates along an arbitrary finite chain of clamped points. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


theorem freq_le (ha : 0 < a) (hab : a ≤ b) : (freq b)^2 ≤ (freq a)^2 :=
  pow_le_pow_left₀ (freq_pos (ha.trans_le hab)).le
    (div_le_div_of_nonneg_left (by positivity) ha hab) 2

theorem defect_add (hg : Continuous g) (hh : Continuous h) (k a b c : ℝ) :
    defect g h k a b + defect g h k b c = defect g h k a c := by
  unfold defect
  rw [← energy_add hh a b c,← energy_add hg a b c]
  ring

theorem Jet.along (p : Jet w f g h) (s : Chain (Pin w f) A a b)
    (hk : 0 ≤ k) (hK : k ≤ (freq A)^2) :
    k * energy f a b ≤ energy g a b ∧ energy (rest f h k) a b ≤ defect g h k a b := by
  induction s with
  | start _ => simp [energy,defect]
  | @push y z s hy hz e ih =>
    have hf := hK.trans (freq_le (sub_pos.mpr hy) (show z-y ≤ A by linarith))
    rw [← energy_add (p.cr k) a y z,← defect_add p.cg p.last k a y z,
      ← energy_add p.cf a y z,← energy_add p.cg a y z,mul_add]
    exact ⟨add_le_add ih.1 ((mul_le_mul_of_nonneg_right hf
      (energy_nonneg f hy.le)).trans (p.wire s.ends.2.1 e hy)),
      add_le_add ih.2 (p.lower s.ends.2.1 e hy hk hf)⟩

theorem prepend {Z : ℝ → Prop} (ha : Z a) (haz : a < z) (hg : z ≤ a + A)
    (s : Chain Z A z b) : Chain Z A a b := by
  induction s with
  | start hz => exact .push (.start ha) haz hg hz
  | push _ h₁ h₂ h₃ ih => exact .push ih h₁ h₂ h₃

theorem Jet.clean (p : Jet w f g h) (s : Chain (Pin w f) A a b)
    (hk : 0 ≤ k) (hK : k ≤ (freq A)^2) :
    0 ≤ defect g h k a b :=
  (energy_nonneg _ s.ends.2.2).trans (p.along s hk hK).2


#print axioms Jet.along
#print axioms prepend
#print axioms Jet.clean
end Sharpness.Packing.Clamp
