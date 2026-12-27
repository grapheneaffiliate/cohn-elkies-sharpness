import HolWave

/-! Conversion of discrete halving estimates to an exponential bound. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

variable {D W C : ℝ} {m : Space d → Space d}

def Tail (e : Space d) (X Y : Set (Space d)) (D W q : ℝ) :=
  ∀ k : ℕ, ∀ x ∈ X, ⟪e,x⟫ < -D-W*k → ∃ y ∈ Y, dist x y ≤ Decay.err q k

theorem Tail.initial (h : Tail e X Y D W q) (hx : x ∈ X) (ht : ⟪e,x⟫ < -D) :
    ∃ y ∈ Y, dist x y ≤ q := by
  simpa only [Decay.err_zero] using h 0 x hx (by simpa using ht)

theorem layer_index (hw : 0 < W) (ht : t < -D) :
    ∃ k : ℕ, t < -D-W*k ∧ -D-W*((k:ℝ)+1) ≤ t := by
  classical
  have hex : ∃ k : ℕ, -D-W*k ≤ t := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((-D-t)/W)
    exact ⟨n,by linarith [(div_lt_iff₀ hw).mp hn]⟩
  have h := Nat.find_spec hex
  have hh : Nat.find hex ≠ 0 := by
    intro hn
    rw [hn,Nat.cast_zero,mul_zero,sub_zero] at h
    exact ht.not_ge h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hh
  have he := Nat.find_min hex (show k < Nat.find hex by omega)
  rw [hk,Nat.cast_succ] at h
  exact ⟨k,lt_of_not_ge he,h⟩

def width (W : ℝ) := Real.log 2 / (2*π*W)

theorem width_pos (hw : 0 < W) : 0 < width W :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem wave_budget (hw : 0 < W) (hq : 0 < q) {k : ℕ} (h : -D-W*((k:ℝ)+1) ≤ t) :
    growth (width W) (1-t) * Decay.err q k ≤ growth (width W) (1+D+W)*q := by
  have hb := width_pos hw
  have he : 2*π*width W*W = Real.log 2 := by unfold width;field_simp
  have hu : growth (width W) (1-t) ≤ growth (width W) (1+D+W)*2^k := by
    have hh : Real.exp ((k:ℝ)*Real.log 2) = 2^k := by
      rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
    unfold growth
    rw [← hh,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*π*width W),
      congrArg (fun z => (k:ℝ)*z) he]
  refine (mul_le_mul_of_nonneg_right hu (Decay.err_pos hq k).le).trans_eq ?_
  rw [Decay.err,one_div,inv_pow]
  field_simp

#print axioms layer_index
#print axioms wave_budget
end Boundary
end Sharpness.Packing.Horizon
