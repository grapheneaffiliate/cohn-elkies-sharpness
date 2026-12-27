import FitSegment

/-! Macroscopic longitudinal estimates by exact dyadic telescoping. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable {Y : State d P} {i : Ix} {u v : Space d}

theorem chain_drift (Y : State d P) (u v : Space d) (n : ℕ)
    (hn : n * ‖u‖ ≤ (1:ℝ)/4) :
    (∫ z in ball (0 : Space d) (1/4), drift Y v ((n:ℝ) • u) z) ≤
      n * (∫ z in ball (0 : Space d) (1/2), drift Y v u z) := by
  induction n with
  | zero => simp [drift]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hn' : (n:ℝ) * ‖u‖ ≤ (1:ℝ)/4 := by linarith [norm_nonneg u]
    have h₀ : 1/4 + ‖(n:ℝ) • u‖ ≤ (1:ℝ)/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      linarith
    obtain ⟨hi,hb⟩ := shift_positive (drift_int Y v u (1/2)) (fun _ => abs_nonneg _) h₀
    rw [Nat.cast_succ,add_smul,one_smul,add_mul,one_mul]
    refine (setIntegral_mono_on (drift_int Y v ((n:ℝ) • u + u) _)
      ((drift_int Y v ((n:ℝ) • u) (1/4)).add hi)
      measurableSet_ball (fun z _ => drift_add Y v _ u z)).trans ?_
    rw [integral_add' (drift_int Y v ((n:ℝ) • u) (1/4)) hi]
    exact add_le_add (ih hn') hb

theorem telescope (Y : State d P) (i : Ix) (hv : ‖v‖ ≤ 1/4) :
    (∫ z in ball (0 : Space d) (1/4), drift Y v v z) ≤
    (∫ z in ball (0 : Space d) (1/2), stepError Y i v z) := by
  let n : ℕ := 2^i.1
  have he : (n:ℝ) = N i := by simp [n,N]
  have hn : (n:ℝ) * ‖h i • v‖ ≤ 1/4 := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (hpos i),← mul_assoc,Nh,one_mul]
    exact hv
  have h₁ := chain_drift Y _ v n hn
  rw [he,smul_smul,Nh,one_smul] at h₁
  simp_rw [step_drift]
  rwa [integral_const_mul]

theorem macroscopic (X : ℕ → State d P) (hr : Tendsto (fun n => (X n).R) atTop atTop)
    (hX : ∀ n, Long (X n)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in (U : Filter ℕ), ∀ v : Space d, ‖v‖ ≤ 1/4 →
      (∫ z in ball (0 : Space d) (1/4), drift (X n) v v z) < ε := by
  obtain ⟨k,hk⟩ := (double.mp (small_steps X hr hX he)).exists
  filter_upwards [hk] with n hn
  intro v hv
  exact (telescope (X n) (k,n) hv).trans_lt (hn v (by linarith))

#print axioms macroscopic
end Tangent
end Sharpness.Packing.Rigid
