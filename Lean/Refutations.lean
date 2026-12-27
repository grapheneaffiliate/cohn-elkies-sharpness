import FullClassification

/-!
# Logical controls
The checker proves the negations of the following erroneous variants, independently
of the separate tests for elaboration failure.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Real
namespace Sharpness.Packing.Audit
open Rigidity

theorem no_extra_dimension :
    ¬ (∀ d : ℕ, 3 ≤ d →
        (density d 1 = ENNReal.ofReal (LP d 1) ↔ d = 8 ∨ d = 16 ∨ d = 24)) :=
  fun h => (strict_sixteen 1 one_pos).ne
    ((h 16 (by decide)).mpr (Or.inr (Or.inl rfl)))

theorem cannot_drop_periods (d : ℕ) (h : d = 8 ∨ d = 24) (r : ℝ) (hr : 0 < r) :
    ¬ (∀ S : Set (Space d), Separated r S →
        upper S = ENNReal.ofReal (LP d r) → Shape r S) := by
  obtain ⟨S,hs,hu,hn,_,_⟩ := counterexample h hr
  exact fun hall => hn (hall S hs hu)

theorem separation_matters :
    ¬ Separated 2 (Eight.lattice : Set (Space 8)) := by
  have h : 8 = 8 ∨ 8 = 24 := Or.inl rfl
  obtain ⟨x,hx,y,hy,hd⟩ := ((shape_self 8).minimum (radius_pos 8) h).2
  have hn : x ≠ y := by
    intro hxy
    rw [hxy,dist_self] at hd
    exact (radius_pos 8).ne hd
  intro hs
  have ht : 2 ≤ dist x y := hs hx hy hn
  rw [hd,radius_eight] at ht
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

theorem count_matters :
    Set.ncard {x : Space 24 | x ∈ (model 24 : Set (Space 24)) ∧ ‖x‖ = 2} ≠ 196559 := by
  rw [model_shell_card]
  decide

theorem fraction_matters : SpherePackingConstant 8 ≠ ENNReal.ofReal (π^4 / 385) := by
  rw [Volume.native_eight]
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < π^4 / 384)).mpr
    (div_lt_div_of_pos_left (by positivity) (by norm_num) (by norm_num))).ne'

theorem intensity_matters :
    ¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Set (Space 24)), VagueStationary μ A 2 2 := by
  rintro ⟨Ω,_,μ,_,A,ha⟩
  have h1 := (MagicBridge.units (Or.inr (rfl : 24 = 24))).1
  rw [radius_twenty_four] at h1
  have hu := uniform (d := 24) (by decide) (r := 2) (by norm_num)
    (c := 3/2) (by linarith)
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0:ℝ)).and hu).exists
  have ht := ha.stationary (by norm_num)
  have he := integral_mono (ht.integrable (by norm_num) hR)
    (integrable_const (3/2 * vol 24 R)) (fun ω => h _ (ht.sep ω))
  rw [ht.intensity R hR,integral_const,probReal_univ,one_smul] at he
  linarith [volume_pos 24 hR]

#print axioms no_extra_dimension
#print axioms cannot_drop_periods
#print axioms separation_matters
#print axioms count_matters
#print axioms fraction_matters
#print axioms intensity_matters
end Sharpness.Packing.Audit
