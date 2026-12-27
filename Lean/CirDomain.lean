import CirFubini
import CirApprox
import CirTail

/-! Exhaustion of the line and continuity of the damped theta series. -/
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

theorem domain_measure (R : ℝ) : volume.real (domain R) = R^2 := by
  rw [domain,Real.volume_real_Icc,show R^2/2 - -(R^2/2) = R^2 by ring,max_eq_left (sq_nonneg _)]

theorem domain_tendsto {F : ℝ → ℂ} (hf : Integrable F) :
    Tendsto (fun R => ∫ u in domain R, F u) atTop (𝓝 (∫ u, F u)) := by
  let S (t : ℝ) := Set.Icc (-t) t
  have hs : (⋃ t, S t) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨|x|,neg_abs_le x,le_abs_self x⟩
  have hm : Monotone S := fun _ _ h => Set.Icc_subset_Icc (neg_le_neg h) h
  have ht := tendsto_setIntegral_of_monotone (fun t => (measurableSet_Icc : MeasurableSet (S t))) hm
    (hf.integrableOn (s:=⋃ t, S t))
  rw [hs,setIntegral_univ] at ht
  exact ht.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0) (α:=ℝ)).atTop_div_const (by norm_num : 0 < (2:ℝ)))

theorem wave_scale (x : ℝ) : Continuous (fun u => wave (u * -x)) :=
  wave_cont.comp (continuous_id.mul continuous_const)

theorem projected_int (hd : 5 ≤ d) (x : ℝ) :
    Integrable (fun u => wave (u * -x) * kernel d u) := by
  apply (kernel_int hd).norm.mono' ((wave_scale x).mul (kernel_cont d)).aestronglyMeasurable
  exact Eventually.of_forall fun y => by simp [wave_norm]

theorem term_cont (a R : ℝ) (x : Space d) : Continuous (fun u => term a R u x) :=
  continuous_const.mul (wave_cont.comp (continuous_id.mul continuous_const))

theorem mass_cont (B : Basis (Fin d) ℝ (Space d)) (ha : 0 < a) (x : Space d) (hR : 0 < R) :
    Continuous (mass B a x R) := by
  unfold mass theta
  apply Continuous.const_mul
  apply continuous_tsum (fun _ => term_cont _ _ _) (term_summable (L:=lattice B) ha hR x 0).norm
  intro z t
  simp only [term_norm,le_refl]

#print axioms domain_tendsto
#print axioms projected_int
#print axioms mass_cont
end Sharpness.Packing.Periodic.Circle
