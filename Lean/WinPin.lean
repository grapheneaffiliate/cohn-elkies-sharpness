import WinDecay

/-! Every sufficiently large zero of the signed radial function clamps its window along every line. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def OneSign (f : Space d → ℂ) (r : ℝ) :=
  (∀ x, r ≤ ‖x‖ → (f x).re ≤ 0) ∨ (∀ x, 0 ≤ (f x).re)

theorem tile_pin (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1) (hs : OneSign f r)
    (x y : Space d) (hr : r < ‖line x e t‖) (hz : ShellZero f (‖line x e t‖^2)) :
    Pin (fun u => D e (V f y) 0 (line x e u)) (fun u => D e (V f y) 1 (line x e u)) t := by
  have heq (u : ℝ) : D e (V f y) 0 (line x e u) =
      (f (line x e u)).re * heat π (line x e u-y) := by
    rw [D_start h h',D_zero h']
  have h₀ : D e (V f y) 0 (line x e t) = 0 := by
    rw [heq,hz.all h.radial rfl,Complex.zero_re,zero_mul]
  have hd := ((V_smooth h h' y).jet he x).first t
  refine ⟨h₀,?_⟩
  rcases hs with hs|hs
  · refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
    have hc : Continuous (line x e) := by unfold line;fun_prop
    have hh := (hc.norm.continuousAt (x:=t)).eventually (lt_mem_nhds hr)
    filter_upwards [hh] with u hu
    change D e (V f y) 0 (line x e u) ≤ D e (V f y) 0 (line x e t)
    rw [h₀,heq]
    exact mul_nonpos_of_nonpos_of_nonneg (hs _ (le_of_lt hu)) (heat_pos _ _).le
  refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun u => ?_) hd
  change D e (V f y) 0 (line x e t) ≤ D e (V f y) 0 (line x e u)
  rw [h₀,heq]
  exact mul_nonneg (hs _) (heat_pos _ _).le

def stripe (e : Space d) (F : Space d → ℝ) (L : ℝ) (x : Space d) :=
  Clamp.energy (fun t => F (line x e t)) (-L) L

theorem local_stripe (h : Side f g) (h' : Side g f) (hs : OneSign f r)
    (p : Clamp.Budget (ShellZero f) s σ k ε L J)
    (hy : 0 < ‖y‖) (he : ‖axis σ y‖ ≤ 1)
    (hx : 2*(‖x-y‖+L) ≤ (2-σ)*‖y‖) (hr : r+‖x-y‖+L < ‖y‖) :
    k * stripe (axis σ y) (D (axis σ y) (V f y) 2) J x +
    ε * stripe (axis σ y) (D (axis σ y) (V f y) 0) J x ≤
    stripe (axis σ y) (D (axis σ y) (V f y) 3) L x := by
  refine p.cover ((V_smooth h h' y).jet he x) (line_rise p.speed hy he hx) (sq_nonneg _) ?_
  intro t ht hz
  have hm := line_near (x:=x) (y:=y) he ht
  have hl := norm_sub_le (line x (axis σ y) t) (line x (axis σ y) t-y)
  rw [sub_sub_cancel] at hl
  exact tile_pin h h' he hs x y (by linarith only [hr,hm,hl]) hz


#print axioms tile_pin
#print axioms local_stripe
end Sharpness.Packing.Window
