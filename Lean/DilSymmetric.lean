import DilSmooth
import DilLimit

/-! Summing symmetric differences on the fixed finite core and controlling the zero frequency. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}

def atScale (s t : Finset (Space d)) (f : Space d → ℂ) (u : ℝ) :=
  samples s t (fun x => f (u • x))

theorem core_symmetric (hf : Smooth f) (s t : Finset (Space d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, |v| ≤ 1/2 →
      atScale s t f (1+v) + atScale s t f (1-v) - 2*samples s t f ≤ C*v^2 := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨(Fintype.card (s × s):ℝ) * t.card * C,by positivity,fun v hv => ?_⟩
  unfold atScale samples
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  have he : (Fintype.card (s × s):ℝ) * t.card * C * v^2 =
      ∑ _i : s × s, ∑ _x ∈ t, C*v^2 := by
    rw [sum_const,card_univ,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    ring
  rw [he]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun x _ => h _ hv _

theorem inv_pair (d : ℕ) (hv : |v| ≤ 1/2) :
    2 ≤ ((1+v)^d)⁻¹ + ((1-v)^d)⁻¹ := by
  have hp : 0 < 1+v := by linarith [(abs_le.mp hv).1]
  have hn : 0 < 1-v := by linarith [(abs_le.mp hv).2]
  have h : 1 ≤ ((1+v)^d)⁻¹ * ((1-v)^d)⁻¹ := by
    rw [← mul_inv,← mul_pow,one_le_inv₀ (by positivity)]
    exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg v])
  have hx : 0 < ((1+v)^d)⁻¹ := by positivity
  have hy : 0 < ((1-v)^d)⁻¹ := by positivity
  nlinarith [sq_nonneg (((1+v)^d)⁻¹ - ((1-v)^d)⁻¹)]

#print axioms core_symmetric
#print axioms inv_pair
end Sharpness.Packing.Periodic.Dilation
