import PerPoisson

/-! Pointwise Poisson summation for every Schwartz function and shift. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

variable (L : Submodule ℤ (Space d)) [DiscreteTopology L]

theorem positive_spacing : ∃ r : ℝ, 0 < r ∧ Separated r (L : Set (Space d)) := by
  obtain ⟨r,hr,he⟩ := Metric.isOpen_singleton_iff.mp (isOpen_discrete ({0} : Set L))
  refine ⟨r,hr,?_⟩
  intro x hx y hy hn
  apply le_of_not_gt
  intro h
  have hh : (⟨x-y,L.sub_mem hx hy⟩ : L) = 0 := he _ (by
    change dist (x-y) (0:Space d) < r
    rwa [dist_zero_right,← dist_eq_norm])
  exact hn (sub_eq_zero.mp (congrArg Subtype.val hh))

theorem rapid_lattice (φ : 𝓢(Space d,ℂ)) : Summable (fun i : L => φ (i:Space d)) := by
  obtain ⟨r,hr,hs⟩ := positive_spacing L
  exact rapid_summable hr hs φ

theorem rapid_majorant (φ : 𝓢(Space d,ℂ)) (hR : 0 ≤ R) :
    ∃ M : L → ℝ, Summable M ∧ ∀ i : L, ∀ x ∈ closedBall (0 : Space d) R,
      ‖φ ((i:Space d)+x)‖ ≤ M i := by
  obtain ⟨r,hr,hs⟩ := positive_spacing L
  obtain ⟨C,hC,h⟩ := rapid_wt φ
  refine ⟨_,(summable_wt hr hs).mul_left (C*(1+R)^(d+2)),fun i x hx => ?_⟩
  have hv : ‖x‖ ≤ R := by simpa using hx
  have hn : 1+‖(i:Space d)‖ ≤ (1+R)*(1+‖(i:Space d)+x‖) := by
    have hh := norm_sub_le ((i:Space d)+x) x
    rw [add_sub_cancel_right] at hh
    nlinarith only [hh,hv,mul_nonneg hR (norm_nonneg ((i:Space d)+x))]
  refine (h _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [wt,wt,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hn _

theorem rapid_shift (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    Summable (fun i : L => φ ((i:Space d)+x)) := by
  obtain ⟨M,hM,h⟩ := rapid_majorant L φ (norm_nonneg x)
  exact Summable.of_norm_bounded hM fun i => h i x (by simp)

theorem rapid_continuous (φ : 𝓢(Space d,ℂ)) :
    Continuous (fun x : Space d => ∑' i : L, φ ((i:Space d)+x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM,h⟩ := rapid_majorant L φ (by positivity : 0 ≤ ‖x‖+1)
  have hc : ContinuousOn (fun x : Space d => ∑' i : L, φ ((i:Space d)+x))
      (closedBall (0 : Space d) (‖x‖+1)) :=
    continuousOn_tsum (f := fun (i : L) (x : Space d) => φ ((i:Space d)+x))
      (fun i => (φ.continuous.comp (continuous_const.add continuous_id)).continuousOn) hM h
  exact hc.continuousAt (closedBall_mem_nhds_of_mem (by simp))

theorem rapid_poisson [IsZLattice ℝ L] (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    (ZLattice.covolume L volume : ℂ) * (∑' i : L, φ ((i:Space d)+x)) =
      ∑' i : dual L, ft φ i * phase (-(i:Space d)) x := by
  have he := poisson L φ.integrable (rapid_continuous L φ)
  rw [← SchwartzMap.fourier_coe] at he
  exact he (rapid_lattice _ _) x

#print axioms positive_spacing
#print axioms rapid_poisson
end Sharpness.Packing.Periodic
