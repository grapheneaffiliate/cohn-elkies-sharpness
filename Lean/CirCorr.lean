import CirTorsion

/-! The square of a complete sum and the autocorrelation of its summand. -/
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

variable {H : Type} [AddCommGroup H] [Fintype H]

def corr (F : H → ℂ) (u : H) := ∑ v, F (u+v)*conj (F v)

theorem corr_sum (F : H → ℂ) :
    ∑ u, corr F u = (↑(‖∑ u, F u‖^2) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,Finset.sum_mul_sum]
  unfold corr
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun i j => F i * conj (F j))]
  exact Finset.sum_congr rfl fun v _ =>
    Equiv.sum_comp (Equiv.addRight v) (fun u => F u * conj (F v))

theorem char_kill {F : H → ℂ} (v : H) (z : ℂ)
    (h : ∀ u, F (v+u) = z * F u) (hn : z ≠ 1) : ∑ u, F u = 0 := by
  have ht : (∑ u, F u) = z * ∑ u, F u := by
    calc
      _ = ∑ u, F (v+u) := (Equiv.sum_comp (Equiv.addLeft v) F).symm
      _ = _ := by simp only [h,← Finset.mul_sum]
  exact (mul_eq_zero.mp (show (z-1) * (∑ u, F u) = 0 by
    rw [sub_mul,one_mul,← ht,sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem corr_nonzero {F R : H → ℂ} (u : H) (hf : ∀ v, ‖F v‖ = 1)
    (hd : ∀ v, F (u+v) = F u * F v * R v)
    (hr : ∀ v w, R (v+w) = R v * R w)
    (hn : corr F u ≠ 0) (v : H) : R v = 1 := by
  by_contra hc
  have he (w : H) : F (u+w)*conj (F w) = F u * R w := by
    rw [hd]
    have ht : F w * conj (F w) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hf,one_pow,Complex.ofReal_one]
    calc
      _ = F u * R w * (F w * conj (F w)) := by ring
      _ = _ := by rw [ht,mul_one]
  apply hn
  simp only [corr,he,← Finset.mul_sum,char_kill (F:=R) v _ (hr v) hc,mul_zero]

theorem corr_bound {F : H → ℂ} (hf : ∀ v, ‖F v‖ = 1) (u : H) :
    ‖corr F u‖ ≤ (Fintype.card H : ℝ) := by
  unfold corr
  apply le_trans (norm_sum_le _ _)
  simp [hf]

#print axioms corr_sum
#print axioms char_kill
#print axioms corr_nonzero
#print axioms corr_bound
end Sharpness.Packing.Periodic.Circle
