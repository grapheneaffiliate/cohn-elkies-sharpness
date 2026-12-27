import FitTransfer

/-! Harmonicity turns control at samples into control of all contact increments. -/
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

theorem rem_sub (Y : State d P) (i : Ix) (z x y : Space d) :
    rem Y i z x - rem Y i z y =
      N i • (Y.w x - Y.w y) - A Y i z ((length Y i)⁻¹ • (x-y)) := by
  unfold rem
  rw [sub_sub_sub_comm,← smul_sub,sub_sub_sub_cancel_right,← map_sub,coord_sub]

theorem rem_scale (Y : State d P) (i : Ix) (z x y : Space d) :
    length Y i • (rem Y i z x - rem Y i z y) =
      Y.R • (Y.w x-Y.w y) - A Y i z (x-y) := by
  rw [rem_sub,smul_sub,smul_smul,show length Y i * N i = Y.R by
    rw [length,mul_assoc,mul_comm (h i),Nh,mul_one],← map_smul,
    smul_inv_smul₀ (length_pos _ _).ne']

theorem rem_harmonic (Y : State d P) (i : Ix) (z : Space d) :
    Harmonic P.r Y.s (rem Y i z) Y.p (6*Y.R) := by
  intro x hx
  have hb : ∑ y ∈ contacts P.r Y.s x, (x-y) = 0 := Y.good.balance _ hx
  have hw := Y.harmonic _ hx
  unfold HarmonicAt at hw ⊢
  simp only [rem_sub,sum_sub_distrib,← smul_sum,← map_sum,hw,hb,smul_zero,map_zero,
    sub_zero]

theorem room (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2) :
    dist (center Y z) Y.p + 3*(length Y i/6) ≤ 6*Y.R := by
  rw [center,State.point_rad,length]
  nlinarith only [Y.pos, mul_le_mul_of_nonneg_left hh Y.pos.le,
    mul_le_mul_of_nonneg_left hz Y.pos.le]

def C₃ (P : Params) (d : ℕ) := 36 * cost P d * C₂ P d

theorem C₃pos (P : Params) (d : ℕ) : 0 < C₃ P d :=
  mul_pos (mul_pos (by norm_num) (cost_pos P d)) (C₂pos P d)

theorem local_energy (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2) (hL : 12*P.r ≤ length Y i)
    (hl : 1 ≤ length Y i) :
    (length Y i)^2 * energy P.r Y.s (rem Y i z) (center Y z) (length Y i/6) ≤
      C₃ P d * (length Y i)^d * bill Y i z := by
  have hp := room (Y:=Y) hh hz
  have h₁ := caccioppoli (Y.good.mono hp) (w:=rem Y i z)
    (fun _ hx => rem_harmonic Y i z _ (window_mono hp hx)) (by linarith)
  rw [show 3*(length Y i/6) = length Y i/2 by ring] at h₁
  have ht := transfer hh hz (by linarith [P.hr] : P.r ≤ length Y i) hl
  unfold localSet at ht
  unfold C₃
  linarith only [h₁,mul_le_mul_of_nonneg_left ht (cost_pos P d).le]

#print axioms local_energy
end Tangent
end Sharpness.Packing.Rigid
