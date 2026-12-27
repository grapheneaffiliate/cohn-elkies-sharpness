import CirMajorant

/-! The total noncentral error is bounded by a constant times R to the half-dimension. -/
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

theorem omit_one {ι : Type*} {F : ι → ℂ} {G : ι → ℝ} {z : ℂ} {C : ℝ}
    (h : HasSum F z) (hg : HasSum G C) (i : ι) (h0 : 0 ≤ G i)
    (he : ∀ j, j ≠ i → ‖F j‖ ≤ G j) : ‖z-F i‖ ≤ C := by
  classical
  refine (h.sub (hasSum_ite_eq i (F i))).norm_le_of_bounded hg (fun j => ?_)
  by_cases hj : j = i
  · subst j
    simpa using h0
  simpa only [ite_eq_right hj,sub_zero] using he j hj

def mass (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d) (R t : ℝ) :=
  (ZLattice.covolume (lattice B) volume : ℂ) * theta (lattice B) a x R t

def widthCap := 1 + 2*π

theorem widthCap_pos : 0 < widthCap := by unfold widthCap;positivity

theorem remainder (hs : Sieve (lattice B) a x n K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ (q : ℕ) [NeZero q] (h : ℤ), IsCoprime h (q:ℤ) →
      ∀ β : ℝ, width R β q ≤ widthCap →
      ‖mass B a x R (h/q+β) - mode B a x h q R β 0‖ ≤ C * R^nu d := by
  have ha := hs.form.pos
  have hf := factor_pos d ha
  have hK := hs.hK
  obtain ⟨F,hF,h0,h₁⟩ := uniform_majorant (dual (lattice B)) widthCap_pos
    (by positivity : 0 < 2*π^2/a)
  have hnn : 0 ≤ ∑' i, F i := tsum_nonneg h0
  refine ⟨factor d a * (K:ℝ)^nu d * (∑' i, F i),by positivity,?_⟩
  intro R hR q hq h hc β hb
  let D := factor d a * (K:ℝ)^nu d * R^nu d
  have hD : 0 ≤ D := by unfold D;positivity
  have he := omit_one (expansion hs hR h q β) (hF.hasSum.mul_left D) 0
    (mul_nonneg hD (h0 _)) (fun i hi =>
      (twist_estimate hs hc hR β i.property).trans
        (mul_le_mul_of_nonneg_left (h₁ _ (width_pos hR β q) hb i hi) hD))
  rw [show factor d a * (K:ℝ)^nu d * (∑' i, F i) * R^nu d = D * ∑' i, F i by dsimp [D];ring]
  exact he

#print axioms omit_one
#print axioms remainder
end Sharpness.Packing.Periodic.Circle
