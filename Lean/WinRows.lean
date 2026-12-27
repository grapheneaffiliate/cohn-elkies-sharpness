import WinPower
import WinAll

/-! Integration of the clamped line estimates over all base points in Euclidean space. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def raw (f : Space d → ℂ) (σ k ε L J : ℝ) (y ξ : Space d) :=
  k * (2*J * ‖mono (axis σ y) (V f y) 2 ξ‖^2) +
    ε * (2*J * ‖V f y ξ‖^2) - 2*L * ‖mono (axis σ y) (V f y) 3 ξ‖^2

theorem raw_int (h : Side f g) (h' : Side g f) (he : ‖axis σ y‖ ≤ 1)
    (k ε L J : ℝ) :
    Integrable (raw f σ k ε L J y) ∧
    (∫ ξ, raw f σ k ε L J y ξ) =
      k * (2*J * power f y (axis σ y) 2) + ε * (2*J * power f y (axis σ y) 0) -
        2*L * power f y (axis σ y) 3 := by
  have h₀ : Integrable (fun ξ => ‖V f y ξ‖^2) := by
    simpa only [mono,pow_zero,one_mul] using mono_sq_int h h' he (n:=0) (by decide) y
  have h₂ := mono_sq_int h h' he (n:=2) (by decide) y
  have h₃ := mono_sq_int h h' he (n:=3) (by decide) y
  have hu := (h₂.const_mul (2*J)).const_mul k
  have hv := (h₀.const_mul (2*J)).const_mul ε
  have ht := h₃.const_mul (2*L)
  refine ⟨(hu.add hv).sub ht,?_⟩
  unfold raw
  have hh := integral_sub (hu.add hv) ht
  simp only [Pi.add_apply] at hh
  rw [hh,integral_add hu hv,power_zero]
  simp only [integral_const_mul,power]

theorem raw_row (h : Side f g) (h' : Side g f) (hs : OneSign f r)
    (p : Clamp.Budget (ShellZero f) s σ k ε L J) (hc : Bound f C) (hC : 0 < C)
    (hd : 0 < δ) (hδ : 4*δ = 2-σ) (hy : 0 < ‖y‖)
    (he : ‖axis σ y‖ ≤ 1) (hL : 2*L ≤ δ*‖y‖) (hr : 4*r < ‖y‖) :
    (∫ ξ, raw f σ k ε L J y ξ) ≤
      ((k+ε)*(2*J)*C * (∫ z : Space d, heat (π/8) z))*heat (π/8*δ^2) y := by
  have h₀ := stripe_power h h' he (n:=0) (by decide) p.inner y
  have h₂ := stripe_power h h' he (n:=2) (by decide) p.inner y
  have h₃ := stripe_power h h' he (n:=3) (by decide) p.outer y
  have hi := ((heat_int d (by positivity : 0 < π/8)).comp_sub_right y).const_mul
    (((k+ε)*(2*J)*C)*heat (π/8*δ^2) y)
  have hu := h₂.1.const_mul k
  have hv := h₀.1.const_mul ε
  have ht := integral_mono (hu.add hv) (h₃.1.add hi)
    (all_stripes h h' hs p hc hC hd hδ hy he hL hr)
  simp only [Pi.add_apply] at ht
  rw [integral_add hu hv,integral_add h₃.1 hi,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_sub_right_eq_self,h₀.2,h₂.2,h₃.2] at ht
  rw [(raw_int h h' he k ε L J).2]
  linarith only [ht]


#print axioms raw_int
#print axioms raw_row
end Sharpness.Packing.Window
