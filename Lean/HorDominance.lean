import HorBackground

/-! Every compact mask in the positive spectrum is dominated by a near-optimal multiplier. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

variable {φ : 𝓢(Space d,ℂ)}
open scoped ComplexConjugate

open HalfMass
variable {g : 𝓢(Space d,ℂ)} {G : Growing d r f}

structure Test (f : Space d → ℂ) where
  φ : 𝓢(Space d,ℂ)
  compact : HasCompactSupport φ
  pos : ∀ w ∈ tsupport φ, 0 < (𝓕 f w).re

theorem Test.dominated (T : Test f) (hf : IntegrableOptimizer r f) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ g : 𝓢(Space d,ℂ), Feasible g r →
      (∀ w, dist (𝓕 g w) (𝓕 f w) < b) → ∀ w, ‖T.φ w‖^2 ≤ C*(𝓕 g w).re := by
  let K := insert (0:Space d) (tsupport T.φ)
  have hc : IsCompact K := IsCompact.insert T.compact _
  obtain ⟨u,hu,hm⟩ := hc.exists_isMinOn (Set.insert_nonempty _ _) hf.contHat.re.continuousOn
  have hp : 0 < (𝓕 f u).re := by
    rcases hu with rfl|hu
    · simp [hf.originHat]
    exact T.pos _ hu
  let b := (𝓕 f u).re/2
  have hb : 0 < b := half_pos hp
  obtain ⟨D,hD,hd⟩ := rapid T.φ 0
  have hC : 0 < D^2/b := div_pos (pow_pos hD _) hb
  refine ⟨b,D^2/b,hb,hC,fun g hg h w => ?_⟩
  by_cases hz : T.φ w = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hC.le (hg.nonneg w)
  have hw : w ∈ K := Set.mem_insert_of_mem _ (subset_closure (s:=Function.support T.φ) hz)
  have ht := h w
  rw [dist_comm,dist_eq_norm] at ht
  have h₁ := Complex.re_le_norm (𝓕 f w - 𝓕 g w)
  rw [Complex.sub_re] at h₁
  have h₂ : 2*b ≤ (𝓕 f w).re := by
    rw [show 2*b = (𝓕 f u).re by unfold b;ring]
    exact hm hw
  have h₃ : ‖T.φ w‖ ≤ D := by simpa using hd w
  exact (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans
    (le_trans (div_mul_cancel₀ (D^2) hb.ne').symm.le
      (mul_le_mul_of_nonneg_left (by linarith) hC.le))

theorem Test.quiet (T : Test f) (hd : 0 < d)
    (hf : IntegrableOptimizer r f) (ha : ApproxOptimizer r f)
    (G : Growing d r f) (he : 0 < ε) :
    ∀ᶠ n in atTop, (∫ y, ‖discrepancy T.φ (G.s n) (G.padded n) y‖^2) <
      ε*(G.s n).card := by
  obtain ⟨b,C,hb,hC,hg⟩ := T.dominated hf
  let η := min (min b (1/4)) (ε/(5*C))
  have hp : 0 < η := by unfold η;positivity
  have hu : η ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hb' : η ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hη : η*(5*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨g,h,h₁,h₂,h₃⟩ := ha η hp
  have hd' := hg g h (fun w => (h₃ w).trans_le hb')
  filter_upwards [G.background hd hp hu h h₁ h₂] with n hn
  rw [(mask_energy T.compact (G.s n) (G.padded n)).2]
  refine ((mask_le T.compact h hd' (G.s n) (G.padded n)).trans_lt
    (mul_lt_mul_of_pos_left hn hC)).trans_le ?_
  linarith only [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) (G.s n).card)]

#print axioms Test.quiet
end Sharpness.Packing.Horizon
