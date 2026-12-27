import DilPoint

/-! A quadratic change of variables on each shell interval with a common integration domain. -/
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

def stop (ρ : ℕ → ℝ) (i : ℕ) := Real.sqrt (ρ (i+1)/ρ i-1)

def sweep (ρ : ℕ → ℝ) (i : ℕ) (v : ℝ) := (1+v^2)*ρ i

def slice (ρ : ℕ → ℝ) (G : ℝ → ℝ) (i : ℕ) :=
  (Set.Ioc 0 (stop ρ i)).indicator (fun v => G (sweep ρ i v) * (2*v*ρ i))

theorem Spacing.stop_bounds (h : Spacing ρ A) (i : ℕ) :
    0 ≤ stop ρ i ∧ stop ρ i ≤ 1/2 ∧ sweep ρ i (stop ρ i) = ρ (i+1) ∧
      (stop ρ i*ρ i)^2 ≤ A := by
  obtain ⟨hl,hr,ha⟩ := h.ratio (h.strict (Nat.lt_succ_self i)).le le_rfl
  have he : (stop ρ i)^2 = ρ (i+1)/ρ i-1 := Real.sq_sqrt (sub_nonneg.mpr hl)
  refine ⟨Real.sqrt_nonneg _,by nlinarith,?_,?_⟩
  · rw [sweep,he,add_sub_cancel,div_mul_cancel₀ _ (h.positive i).ne']
  rw [mul_pow,he]
  exact ha

theorem slice_on {G : ℝ → ℝ} (hg : Continuous G) (ρ : ℕ → ℝ) (i : ℕ) :
    IntegrableOn (slice ρ G i) (Set.Ioc 0 (1/2)) := by
  have hc : Continuous (fun v => G (sweep ρ i v) * (2*v*ρ i)) := by unfold sweep;fun_prop
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.indicator measurableSet_Ioc

theorem Spacing.slice_eq (h : Spacing ρ A) {G : ℝ → ℝ} (hg : Continuous G) (i : ℕ) :
    (∫ v in Set.Ioc (0:ℝ) (1/2), slice ρ G i v) = ∫ r in ρ i..ρ (i+1), G r := by
  obtain ⟨hs,ht,he,_⟩ := h.stop_bounds i
  have hd (v : ℝ) : HasDerivAt (sweep ρ i) (2*v*ρ i) v := by
    simpa [sweep] using! ((((hasDerivAt_id' v).pow 2).const_add 1).mul_const (ρ i))
  have hu := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=stop ρ i) (f':=fun v => 2*v*ρ i) (fun v _ => hd v) (by fun_prop) hg
  rw [he,show sweep ρ i 0 = ρ i by simp [sweep],intervalIntegral.integral_of_le hs] at hu
  rw [slice,setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht)]
  exact hu

#print axioms Spacing.stop_bounds
#print axioms slice_on
#print axioms Spacing.slice_eq
end Sharpness.Packing.Periodic.Dilation
