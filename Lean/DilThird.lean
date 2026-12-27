import DilFifth

/-! The third absolute moment by adjacent intervals and radial integration. -/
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
variable {ρ : ℕ → ℝ} {A c : ℝ} {F : ℝ → ℝ}

theorem Stream.partial (h : Stream d ρ F A c) (hd : 2 ≤ d) (n : ℕ) :
    (∫ r in ρ 0..ρ n, ‖weighted d F r‖) ≤ (1/2)*(tailFactor d A*c) := by
  let G := fun r => ‖weighted d F r‖
  have hg : Continuous G := (continuous_id.pow (d+2) |>.mul h.cont).norm
  let I := Set.Ioc (0:ℝ) (1/2)
  have hi (i) (_ : i ∈ range n) : IntegrableOn (slice ρ G i) I := slice_on hg _ _
  have he : (∫ v in I, ∑ i ∈ range n, slice ρ G i v) = ∫ r in ρ 0..ρ n, G r := by
    rw [integral_finsetSum _ hi]
    unfold I
    simp_rw [h.toSpacing.slice_eq hg]
    exact intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hg.intervalIntegrable _ _)
  rw [← he]
  have hc : IntegrableOn (fun _ : ℝ => tailFactor d A*c) I :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine (setIntegral_mono_on (integrable_finsetSum _ hi) hc measurableSet_Ioc
    (fun v hv => h.slice_sum hd hv _)).trans ?_
  rw [setIntegral_const,smul_eq_mul,show volume.real I = 1/2 by
    unfold I;rw [Real.volume_real_Ioc];norm_num]

theorem Stream.third (h : Stream d ρ F A c) (hd : 2 ≤ d) :
    IntegrableOn (weighted d F) (Set.Ioi 0) := by
  have hg : Continuous (weighted d F) := (continuous_id.pow _).mul h.cont
  have hu : IntegrableOn (weighted d F) (Set.Ioi (ρ 0)) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded _ _
      (fun _ => hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      h.grows (Eventually.of_forall (h.partial hd))
  have hl : IntegrableOn (weighted d F) (Set.Icc 0 (ρ 0)) := hg.integrableOn_Icc
  refine (hl.union hu).mono_set fun t ht => ?_
  exact (le_or_gt t (ρ 0)).imp (fun he => ⟨(Set.mem_Ioi.mp ht).le,he⟩) id

theorem Stream.third_space (h : Stream d ρ F A c) (hd : 2 ≤ d)
    (hf : ∀ x : Space d, F ‖x‖ = ‖f x‖) : Integrable (fun x : Space d => ‖x‖^3*‖f x‖) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  simp_rw [← hf]
  rw [integrable_fun_norm_addHaar volume (f:=fun r => r^3 * F r)]
  simp only [smul_eq_mul,finrank_euclideanSpace_fin,← mul_assoc,← pow_add,
    show d-1+3 = d+2 by omega]
  exact h.third hd

#print axioms Stream.partial
#print axioms Stream.third
#print axioms Stream.third_space
end Sharpness.Packing.Periodic.Dilation
