import DilFinite

/-! The real Poisson inequality with arbitrary finite selections on both sides. -/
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

def samples (s t : Finset (Space d)) (g : Space d → ℂ) :=
  ∑ i : s × s, ∑ x ∈ t, (g (x+diff i)).re

theorem full_power (h : Reps J X s) (h₀ : 0 ∈ X) (hw : w ∈ dual (hullZ X)) :
    power s (-w) = (s.card:ℝ)^2 := by
  have he := h.amp_period h₀ ((dual (hullZ X)).neg_mem hw) 0
  rw [zero_add,amp_at_zero] at he
  rw [power,he,Complex.norm_natCast]

theorem crop [DiscreteTopology J] [IsZLattice ℝ J] (h : Reps J X s)
    (h₀ : 0 ∈ X) (hv : ZLattice.covolume J volume = s.card)
    (ht : ∀ x ∈ t, x ∈ J) (hk : ∀ w ∈ K, w ∈ dual (hullZ X))
    (hn : ∀ w, 0 ≤ (𝓕 φ w).re)
    (hp : ∀ i : s × s, ∀ x ∈ J, x ∉ t → (φ (x+diff i)).re ≤ 0) :
    (s.card:ℝ) * (∑ w ∈ K, (𝓕 φ w).re) ≤ samples s t φ := by
  have hs : 0 < (s.card:ℝ) := by rw [← hv];exact ZLattice.covolume_pos _ _
  have h₁ := sum_le (F:=fun w => (𝓕 φ w).re * power s (-w)) (rec_sum (J:=J) φ s)
    (s:=K) (fun w hw x hx => hk w hw x (h.sub_hull h₀ hx))
    (fun w _ _ => mul_nonneg (hn w) (sq_nonneg _))
  rw [hv] at h₁
  have h₂ (i : s × s) := le_sum (F:=fun x => (φ (x+diff i)).re)
    (real_sum (rapid_shift J φ (diff i)).hasSum) ht (hp i)
  refine le_of_mul_le_mul_left ?_ hs
  refine le_trans ?_ (h₁.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h₂ i)) hs.le))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [full_power h h₀ (hk w hw)]
  exact le_of_eq (by ring)

theorem crop_scaled [DiscreteTopology J] [IsZLattice ℝ J] (h : Reps J X s)
    (h₀ : 0 ∈ X) (hv : ZLattice.covolume J volume = s.card)
    (ht : ∀ x ∈ t, x ∈ J) (hk : ∀ w ∈ K, w ∈ dual (hullZ X))
    (hu : 0 < u) (hf : Feasible φ r)
    (hp : ∀ i : s × s, ∀ x ∈ J, x ∉ t → r ≤ ‖u • (x+diff i)‖) :
    (s.card:ℝ) * (∑ w ∈ K, (u^d)⁻¹ * (𝓕 φ (u⁻¹ • w)).re) ≤
      samples s t (fun x => φ (u • x)) := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (HalfMass.scale hu) φ
  have he (w : Space d) : (𝓕 g w).re = (u^d)⁻¹ * (𝓕 φ (u⁻¹ • w)).re := by
    have he' : 𝓕 g w = (u^Module.finrank ℝ (Space d))⁻¹ • 𝓕 φ (u⁻¹ • w) := rescale φ hu w
    rw [he',Complex.smul_re,smul_eq_mul,finrank_euclideanSpace_fin]
  have hh := crop (φ:=g) h h₀ hv ht hk
    (fun w => by rw [he]; exact mul_nonneg (by positivity) (hf.nonneg _))
    (fun i x hx hxt => hf.tail _ (hp i x hx hxt))
  simp only [he] at hh
  exact hh

#print axioms full_power
#print axioms crop
#print axioms crop_scaled
end Sharpness.Packing.Periodic.Dilation
