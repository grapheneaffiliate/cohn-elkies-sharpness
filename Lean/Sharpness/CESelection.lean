import Sharpness.CESpecial
import Sharpness.ExPoissonExamples
import Sharpness.MinBound

/-! The precise geometric selection problem and the possible normalized
minimum lengths. All lattice vectors satisfy the quantitative Fourier test. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped SchwartzMap FourierTransform
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ}

def Special (r : ℝ) (S : Set (Space d)) : Prop :=
  Separated r S ∧ upper S = 1 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Persistent r (x-y)

theorem sharp_iff_special (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ ∃ S : Set (Space d), Special (unitRadius d) S := by
  rw [sharp_iff_unit d hd r hr]
  refine ⟨fun h => special_packing hd (unitRadius_pos d) (lp_unit d hd) h,?_⟩
  rintro ⟨S,hs,he,_⟩
  have hu := cohn_elkies d hd _ (unitRadius_pos d)
  rw [lp_unit d hd,ENNReal.ofReal_one] at hu
  exact le_antisymm hu (he.symm.trans_le (le_iSup_of_le S (le_iSup_of_le hs le_rfl)))

theorem lattice_special {r : ℝ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]
    [IsZLattice ℝ L] (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (hs : Separated r (L : Set (Space d))) : Special r (L : Set (Space d)) := by
  refine ⟨hs,lattice_upper_one L hv,?_⟩
  intro x hx y hy hn U _ hU hu
  obtain ⟨b,hb,h⟩ := hu
  obtain ⟨f,hf,hf₁,hf₂,hf₃⟩ := h b hb
  have ht := lattice_value_bound L hi hv hs hf (L.sub_mem hx hy) (sub_ne_zero.mpr hn)
  have hh := hf₃ _ hU (by rw [← dist_eq_norm];exact hs hx hy hn)
  linarith [(abs_le.mp (Complex.abs_re_le_norm (f (x-y)))).1,norm_nonneg (𝓕 f (x-y))]

theorem patches_iff_special_grid (hd : 0 < d) :
    Patches d (unitRadius d) ↔
      ∃ S : Set (Space d), Special (unitRadius d) S ∧ SquaredGrid 2 S := by
  constructor
  · intro hp
    obtain ⟨L,_,_,hi,hv,he,hs⟩ := (patches_iff_lattice hd).mp hp
    refine ⟨_,lattice_special L hi hv hs,?_⟩
    intro x hx y hy _
    rw [dist_eq_norm]
    exact he _ (L.sub_mem hx hy)
  rintro ⟨S,⟨hs,hu,_⟩,hg⟩
  refine grid_patches (unitRadius_pos d) hs hg ?_
  rw [hu,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff one_pos]
  exact grid_threshold.2

theorem grid_witness {r : ℝ} (hr : 0 < r) (h : EvenCertificate d r) : Patches d r := by
  obtain ⟨L,_,_,_,hv,he,hs⟩ := h
  refine grid_patches hr hs ?_ ?_
  · intro x hx y hy _
    rw [dist_eq_norm]
    exact he _ (L.sub_mem hx hy)
  rw [lattice_upper_one L hv,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff one_pos]
  exact grid_threshold.2

theorem eight_patches : Patches 8 (Real.sqrt 2) :=
  grid_witness (by positivity) eight_lattice

theorem leech_patches : Patches 24 2 :=
  grid_witness (by norm_num) leech_lattice

theorem patch_index (hd : 0 < d) (hp : Patches d (unitRadius d)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ d/24+1 ∧ unitRadius d ^ 2 = 2*n := by
  let r := unitRadius d
  let n := ⌈r^2/2⌉₊
  have hr : 0 < r := unitRadius_pos d
  have hn : r^2/2 ≤ n := Nat.le_ceil _
  have hmax := dense_grid_minimum d hd ((patches_iff_grid hd).mp hp) (minimum_bound d hd)
  have hle : n ≤ d/24+1 := Nat.ceil_le.mpr (by unfold r; linarith)
  refine ⟨n,?_,hle,?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  change r^2 = 2*n
  refine le_antisymm (by linarith) (le_of_not_gt ?_)
  intro hlt
  have heps : 0 < Real.sqrt (2*n)-r := sub_pos.mpr (Real.lt_sqrt_of_sq_lt hlt)
  obtain ⟨S,⟨hs,hu,_⟩,hg⟩ := (patches_iff_special_grid hd).mp hp
  have he : upper S = ENNReal.ofReal (LP d r) := by
    rw [hu,show LP d r = 1 from lp_unit d hd,ENNReal.ofReal_one]
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := near_contact hd hr (comparison d hd) he _ heps
  obtain ⟨m,hm⟩ := hg hx hy hne
  have hlow : r ≤ dist x y := hs hx hy hne
  have hnm : n ≤ m := Nat.ceil_le.mpr (by nlinarith)
  have hn' : (n:ℝ) ≤ m := by exact_mod_cast hnm
  nlinarith [Real.sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity)]

#print axioms sharp_iff_special
#print axioms lattice_special
#print axioms patches_iff_special_grid
#print axioms eight_patches
#print axioms leech_patches
#print axioms patch_index
end Sharpness.Packing
