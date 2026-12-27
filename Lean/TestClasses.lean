import SharpPair

/-!
# Intervening Fourier test classes and exact Schwartz witnesses

The whole range of test classes between the two programs has the same
infimum. At each sharp dimension every one of these classes contains the
same ratio-minimizing radial Schwartz function, at each positive scale.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped SchwartzMap FourierTransform
namespace Sharpness.Packing.Extension
open HalfMass MagicBridge
variable {d : ℕ} {r : ℝ} {C : Set (Space d → ℂ)}

def costsOf (C : Set (Space d → ℂ)) : Set ℝ :=
  {x | ∃ f ∈ C, x = (f 0).re / (𝓕 f 0).re}

structure Intermediate (r : ℝ) (C : Set (Space d → ℂ)) : Prop where
  contains : ∀ f : 𝓢(Space d, ℂ), Feasible f r → (f : Space d → ℂ) ∈ C
  valid : ∀ f ∈ C, Test r f

def schwartzTests (d : ℕ) (r : ℝ) : Set (Space d → ℂ) :=
  {f | ∃ g : 𝓢(Space d, ℂ), Feasible g r ∧ f = (g : Space d → ℂ)}

theorem schwartz_intermediate (d : ℕ) (r : ℝ) : Intermediate r (schwartzTests d r) := by
  refine ⟨fun f hf => ⟨f,hf,rfl⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact test_of_schwartz hg

theorem continuous_intermediate (d : ℕ) (r : ℝ) :
    Intermediate r {f : Space d → ℂ | Test r f} :=
  ⟨fun _ h => test_of_schwartz h, fun _ h => h⟩

theorem Intermediate.inclusions (h : Intermediate r C) :
    Ratios (Space d) r ⊆ costsOf C ∧ costsOf C ⊆ quotients d r := by
  constructor
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,h.contains _ hf,rfl⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,h.valid _ hf,rfl⟩

theorem Intermediate.value (h : Intermediate r C) (hr : 0 < r) :
    (costsOf C).Nonempty ∧ IsGLB (costsOf C) (LP d r) ∧ sInf (costsOf C) = LP d r := by
  have hn := (Ratios_nonempty (Space d) hr).mono h.inclusions.1
  have hl : LP d r ∈ lowerBounds (costsOf C) := by
    rintro x ⟨f,hf,rfl⟩
    have ht := h.valid _ hf
    exact (le_div_iff₀ ht.pos).mpr (ht.bound hr)
  have hg : IsGLB (costsOf C) (LP d r) :=
    ⟨hl, fun _ ha => le_csInf (Ratios_nonempty _ hr) fun _ hx => ha (h.inclusions.1 hx)⟩
  exact ⟨hn,hg,hg.sInf_eq⟩

theorem schwartz_minimum (hd : d = 8 ∨ d = 24) (hr : 0 < r) :
    IsLeast (Ratios (Space d) r) (LP d r) := by
  have hm : RawTest d (radius d) := by
    rcases hd with rfl | rfl
    · rw [radius_eight]
      exact raw_eight
    · rw [radius_twenty_four]
      exact raw_twenty_four
  obtain ⟨f,hf,hq⟩ := exact_of_raw hm
  refine ⟨?_,fun _ hx => csInf_le (ratios_bdd _ _) hx⟩
  rw [lp_scale d (radius d) r (radius_pos d) hr, (units hd).1]
  exact ratio_scale d _ _ (radius_pos d) hr ⟨f,hf,hq.symm⟩

theorem no_empty_class (d : ℕ) (hr : 0 < r) :
    ¬ Intermediate r (∅ : Set (Space d → ℂ)) := by
  intro h
  obtain ⟨_,_,hf,_⟩ := (h.value hr).1
  exact hf

theorem concrete_schwartz :
    (∃ f : 𝓢(Space 8, ℂ), Feasible f 1 ∧ cost f = 16) ∧
    (∃ g : 𝓢(Space 24, ℂ), Feasible g 2 ∧ cost g = 1) := by
  have h₈ : 8 = 8 ∨ 8 = 24 := .inl rfl
  have h₂₄ : 24 = 8 ∨ 24 = 24 := .inr rfl
  obtain ⟨f,hf,hc⟩ := (schwartz_minimum h₈ one_pos).1
  obtain ⟨g,hg,hk⟩ := (schwartz_minimum h₂₄ (by norm_num : (0:ℝ) < 2)).1
  refine ⟨⟨f,hf,hc.symm.trans ?_⟩,⟨g,hg,hk.symm.trans ?_⟩⟩
  · rw [lp_scale 8 (radius 8) 1 (radius_pos 8) one_pos, (units h₈).1, div_one, mul_one]
    rw [show 8 = 2 * 4 from rfl, pow_mul, radius_sq]
    norm_num
  · rw [← radius_twenty_four]
    exact (units h₂₄).1

/-- The witness is chosen before the test class and before the packing. -/
theorem common_witness (hd : d = 8 ∨ d = 24) (hr : 0 < r) :
    ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ cost f = LP d r ∧
      (∀ C : Set (Space d → ℂ), Intermediate r C →
        (f : Space d → ℂ) ∈ C ∧ IsLeast (costsOf C) (cost f)) ∧
      (∀ S : Set (Space d), Separated r S →
        (upper S = ENNReal.ofReal (cost f) ↔ upper S = density d r)) := by
  obtain ⟨f,hf,hq⟩ := (schwartz_minimum hd hr).1
  have hc : cost f = LP d r := hq.symm
  refine ⟨f,hf,hc,fun C h => ⟨h.contains f hf,⟨⟨f,h.contains f hf,rfl⟩,?_⟩⟩,?_⟩
  · rw [hc]
    exact (h.value hr).2.1.1
  · intro S _
    rw [hc,sharp hd r hr]

theorem Intermediate.classification (h : Intermediate r C) (hd : 3 ≤ d) (hr : 0 < r) :
    (density d r = ENNReal.ofReal (sInf (costsOf C)) ↔ d = 8 ∨ d = 24) ∧
    ((∃ (S : Set (Space d)) (f : Space d → ℂ), Separated r S ∧ f ∈ C ∧
        upper S = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re)) ↔ d = 8 ∨ d = 24) := by
  rw [(h.value hr).2.2]
  refine ⟨(Sharpness.Packing.classification d hd r hr).2,⟨?_,?_⟩⟩
  · rintro ⟨S,f,hs,hf,he⟩
    exact (sharp_pair_exists d hd r hr).mp ⟨S,f,hs,h.valid _ hf,he⟩
  · intro hm
    obtain ⟨f,_,_,hC,hS⟩ := common_witness hm hr
    obtain ⟨S,hs,hu⟩ := density_attained d (by omega) r hr
    exact ⟨S,f,hs,(hC C h).1,(hS S hs).mpr hu⟩

#print axioms schwartz_intermediate
#print axioms continuous_intermediate
#print axioms Intermediate.inclusions
#print axioms Intermediate.value
#print axioms schwartz_minimum
#print axioms no_empty_class
#print axioms concrete_schwartz
#print axioms common_witness
#print axioms Intermediate.classification

end Sharpness.Packing.Extension
