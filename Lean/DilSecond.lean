import DilFinite

/-! A symmetric second difference estimated by two applications of the mean value inequality. -/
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

theorem second_diff {F G H : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt F (G t) t) (hg : ∀ t, HasDerivAt G (H t) t)
    (hh : ∀ t ∈ Set.Icc (1/2:ℝ) (3/2), |H t| ≤ a) (ha : 0 < a)
    (hv : |v| ≤ 1/2) :
    |F (1+v)+F (1-v)-2*F 1| ≤ 2*a*v^2 := by
  let z := fun u : ℝ => F (1+u) + F (1-u)
  have h (u : ℝ) : HasDerivAt z (G (1+u)-G (1-u)) u := by
    have hu := ((hf (1+u)).comp u ((hasDerivAt_id' u).const_add 1)).add
      ((hf (1-u)).comp u ((hasDerivAt_id' u).const_sub 1))
    simpa only [z,Function.comp_def,mul_neg,mul_one,sub_eq_add_neg] using! hu
  have hb (u : ℝ) (hu : u ∈ Set.Icc (-|v|) |v|) :
      ‖G (1+u)-G (1-u)‖ ≤ 2*a*|v| := by
    obtain ⟨hl,hr⟩ := hu
    have h₁ : 1+u ∈ Set.Icc (1/2:ℝ) (3/2) := ⟨by linarith,by linarith⟩
    have h₂ : 1-u ∈ Set.Icc (1/2:ℝ) (3/2) := ⟨by linarith,by linarith⟩
    refine ((convex_Icc (1/2:ℝ) (3/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg t).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs];exact hh _ ht) h₂ h₁).trans ?_
    rw [show 1+u-(1-u) = 2*u by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    nlinarith [abs_le.mpr (show -|v| ≤ u ∧ u ≤ |v| from ⟨hl,hr⟩)]
  have hu := (convex_Icc (-|v|) |v|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h t).hasDerivWithinAt) hb (show (0:ℝ) ∈ Set.Icc (-|v|) |v| from
      ⟨neg_nonpos.mpr (abs_nonneg v),abs_nonneg v⟩) (abs_le.mp (le_refl |v|))
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,mul_assoc,← sq,sq_abs] at hu
  simpa only [z,add_zero,sub_zero,two_mul] using hu

#print axioms second_diff
end Sharpness.Packing.Periodic.Dilation
