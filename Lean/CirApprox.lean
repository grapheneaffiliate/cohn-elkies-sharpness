import CirArcs

/-! The pointwise comparison on the full integration interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

def domain (R : ℝ) := Set.Icc (-(R^2/2)) (R^2/2)

theorem mem_window (hR : 0 < R) (hu : u ∈ domain R) : u/R^2 ∈ window := by
  have hu' : |u| ≤ R^2/2 := abs_le.mpr hu
  apply abs_le.mp
  rw [abs_div,abs_of_pos (by positivity : 0 < R^2),div_le_iff₀ (by positivity)]
  linarith

theorem comparison (hd : 5 ≤ d) (hs : Sieve (lattice B) a x n K) (hm : Clears n m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ t ∈ window,
      ‖mass B a x R t - (↑(factor d a * R^d) : ℂ) * kernel d (R^2*t)‖ ≤
        C * R^nu d + factor d a * R^d * arcs d R m (R^2*t) := by
  obtain ⟨C,hC,h⟩ := remainder hs
  have hf := factor_pos d hs.form.pos
  refine ⟨C+factor d a,by positivity,fun R h4 t ht => ?_⟩
  have hR : 0 < R := by linarith
  have ha := mul_nonneg (by positivity : 0 ≤ factor d a * R^d)
    (arcs_nonneg d R m (R^2*t))
  rcases le_or_gt |t| (1/R) with ho|ho
  · have hw := width_le hR (by decide : 0 < 1) (by simp;linarith : ((1:ℕ):ℝ) ≤ R)
      (by simpa using ho : |t| ≤ 1/(R*((1:ℕ):ℝ)))
    have hh := h R hR 1 0 ⟨0,1,by simp⟩ t hw
    rw [Int.cast_zero,zero_div,zero_add,center_identity hs.form.pos hR] at hh
    rw [add_mul]
    linarith [mul_pos hf (by positivity : 0 < R^nu d)]
  obtain ⟨q,hq,p,hp,hc,hw⟩ := cover h4 ht ho
  let _ : NeZero q := ⟨by have := (mem_Icc.mp hq).1;omega⟩
  have hh := h R hR q p hc _ hw
  rw [add_sub_cancel] at hh
  have hb := small_or_band hs hR hm hq hp hc t
  have hb' := kernel_factor_outer hd hs.form.pos hR ho.le
  refine (norm_sub_le _ _).trans ?_
  have hmass := (norm_le_norm_sub_add (mass B a x R t) (mode B a x p q R (t-p/q) 0))
  linarith only [hh,hb,hb',hmass]

theorem scaled (hd : 5 ≤ d) (hs : Sieve (lattice B) a x n K) (hm : Clears n m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ u ∈ domain R,
      ‖mass B a x R (u/R^2) - (↑(factor d a * R^d) : ℂ) * kernel d u‖ ≤
        C * R^nu d + factor d a * R^d * arcs d R m u := by
  obtain ⟨C,hC,h⟩ := comparison hd hs hm
  refine ⟨C,hC,fun R h4 u hu => ?_⟩
  have hR : 0 < R := by linarith
  have h' := h R h4 _ (mem_window hR hu)
  rwa [mul_div_cancel₀ _ (by positivity : R^2 ≠ 0)] at h'

#print axioms comparison
#print axioms scaled
end Sharpness.Packing.Periodic.Circle
