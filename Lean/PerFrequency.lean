import PerProbe

/-! The motif has unit intensity and only zero spectral values at active nonzero frequencies. -/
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

def amp (s : Finset (Space d)) (w : Space d) := ∑ p ∈ s, phase w p

def Active (L : Submodule ℤ (Space d)) (s : Finset (Space d)) (w : Space d) :=
  w ∈ dual L ∧ amp s w ≠ 0

theorem amp_at_zero (s : Finset (Space d)) : amp s 0 = (s.card : ℂ) := by
  simp [amp,phase]

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem select_frequency (hw : w ∈ dual L) (hs : Separated r (dual L : Set (Space d)))
    {φ : 𝓢(Space d,ℂ)} (h₁ : φ w = 1) (h₂ : ∀ x, r ≤ dist x w → φ x = 0) (p : Space d) :
    (ZLattice.covolume L volume : ℂ) * (∑' u : L, ft φ ((u:Space d)+p)) = phase w p := by
  let i : dual L := ⟨-w,(dual L).neg_mem hw⟩
  rw [rapid_poisson,tsum_eq_single i]
  · rw [ft_reversal,show -(i:Space d) = w from neg_neg _,h₁,one_mul]
  intro j hj
  have he : -(j:Space d) ≠ w := fun he => hj (Subtype.ext (by
    change (j:Space d) = -w
    rw [← he,neg_neg]))
  have hd : r ≤ dist (-(j:Space d)) w := hs ((dual L).neg_mem j.property) hw he
  rw [ft_reversal,h₂ _ hd,zero_mul]

theorem match_frequency (h : Reps L X s) (hr : 0 < r) (hs : Separated r X)
    (ht : Spectral g X) (hc : Continuous g) (hw : w ∈ dual L) (hg : 0 < (g w).re) :
    amp s w = if w = 0 then (ZLattice.covolume L volume : ℂ) else 0 := by
  obtain ⟨a,ha,hd⟩ := positive_spacing (dual L)
  obtain ⟨φ,hφ,hp,h₁,h₂⟩ := test_at hc hg ha
  have he := h.series_eq (g:=ft φ) (rapid_summable hr hs _)
  rw [ht φ hφ hp] at he
  have heq : amp s w = (ZLattice.covolume L volume : ℂ) * φ 0 := by
    rw [he,mul_sum,amp]
    exact sum_congr rfl fun p _ => (select_frequency hw hd h₁ h₂ p).symm
  rw [heq]
  split_ifs with h₀
  · rw [← h₀,h₁,mul_one]
  rw [h₂ 0 (hd (dual L).zero_mem hw (Ne.symm h₀)),mul_zero]

variable {P : Rigid.Params}

theorem intensity (h : Reps L X s) (hw : Witness P f X) :
    ZLattice.covolume L volume = (s.card : ℝ) := by
  have he := match_frequency h P.hr hw.sep hw.tests hw.high.continuous
    (dual L).zero_mem (by rw [hw.opt.originHat];norm_num)
  rw [amp_at_zero,ite_eq_left rfl] at he
  exact_mod_cast he.symm

theorem active_zero (h : Reps L X s) (hw : Witness P f X)
    (ha : Active L s w) (hn : w ≠ 0) : 𝓕 f w = 0 := by
  have hn' : ¬0 < (𝓕 f w).re := by
    intro hp
    have he := match_frequency h P.hr hw.sep hw.tests hw.high.continuous ha.1 hp
    exact ha.2 (he.trans (ite_eq_right hn))
  exact Complex.ext (le_antisymm (le_of_not_gt hn') (hw.opt.nonneg _)) (hw.opt.realHat _)

#print axioms intensity
#print axioms active_zero
end Sharpness.Packing.Periodic
