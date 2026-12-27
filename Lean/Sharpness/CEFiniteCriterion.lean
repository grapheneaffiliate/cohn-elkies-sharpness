import Sharpness.CEFiniteLattice
import Sharpness.CELatticeLower
import Sharpness.CEClassification

/-! A finite-window criterion and a parameterized reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory Filter Metric
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {r : ℝ}

/-- Each size and radius are fixed before the accuracy is varied. -/
def Patches (d : ℕ) (r : ℝ) : Prop :=
  ∀ T : ℝ, ∃ R : ℝ, T < R ∧ ∃ n : ℕ,
    1 / Real.sqrt 2 * vol d (R+r+r+2*(d:ℝ)*r) < n ∧ ApproxPatch d n r R

theorem one_patch (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ,
    1 / Real.sqrt 2 * vol d (R+r+r+2*(d:ℝ)*r) < n →
    ApproxPatch d n r R → EvenCertificate d r := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (finite_span hd hr hl)
  filter_upwards [eventually_ge_atTop M] with R hR
  intro n hn h
  obtain ⟨s,hcard,hb,hs,hg⟩ := close_patch hr h
  rw [← hcard] at hn
  have hsmall := (mul_le_mul_of_nonneg_left
    (vol_mono d (le_add_of_nonneg_right (a := R+r+r)
      (by positivity : 0 ≤ 2*(d:ℝ)*r))) (by positivity : 0 ≤ 1 / Real.sqrt 2)).trans_lt hn
  obtain ⟨b,hb'⟩ := hM (R+r) (hR.trans (le_add_of_nonneg_right hr.le)) s hs hb hsmall
  exact finite_lattice hr s hs hg hb hn b hb'

theorem patches_certificate (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (h : Patches d r) : EvenCertificate d r := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (one_patch hd hr hl)
  obtain ⟨R,hR,n,hc,ha⟩ := h M
  exact hM R hR.le n hc ha

theorem grid_patches (hr : 0 < r) {S : Set (Space d)} (hs : Separated r S)
    (hg : SquaredGrid 2 S) (he : ENNReal.ofReal (1 / Real.sqrt 2) < upper S) :
    Patches d r := by
  intro T
  by_contra! hn
  apply he.not_ge
  apply window_limit d (r+r+2*(d:ℝ)*r) (by positivity) S _ (by positivity)
  intro ε hε
  filter_upwards [eventually_gt_atTop T] with R hR
  intro s hsub
  have ha : ApproxPatch d s.card r R := by
    intro δ hδ
    let p := s.equivFin.symm
    refine ⟨fun i => (p i).val,fun i => ball_subset_closedBall ((hsub (p i).property).2),?_⟩
    intro i j hne
    have hxi := (hsub (p i).property).1
    have hxj := (hsub (p j).property).1
    have hne' : (p i).val ≠ (p j).val := fun e => hne (p.injective (Subtype.ext e))
    obtain ⟨m,hm⟩ := hg hxi hxj hne'
    exact ⟨(hs hxi hxj hne').trans (le_add_of_nonneg_right hδ.le),m,by simp [hm,hδ.le]⟩
  have hv : 0 ≤ vol d (R+r+r+2*(d:ℝ)*r) := ENNReal.toReal_nonneg
  have hl := le_of_not_gt (fun h => hn R hR s.card h ha)
  rw [show R+(r+r+2*(d:ℝ)*r) = R+r+r+2*(d:ℝ)*r by ring]
  exact hl.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by simpa using hε.le)) hv)

theorem certificate_grid (h : EvenCertificate d (unitRadius d)) : DenseGrid d := by
  obtain ⟨L,_,_,_,hv,hev,hsep⟩ := h
  refine ⟨(L : Set (Space d)),hsep,?_,?_⟩
  · rw [lattice_upper_one L hv,← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact grid_threshold.2
  · intro x hx y hy _
    rw [dist_eq_norm]
    exact hev _ (L.sub_mem hx hy)

theorem patches_iff_grid (hd : 0 < d) :
    Patches d (unitRadius d) ↔ DenseGrid d := by
  constructor
  · intro h
    exact certificate_grid (patches_certificate hd (unitRadius_pos d) (lp_unit d hd) h)
  · rintro ⟨S,hs,he,hg⟩
    exact grid_patches (unitRadius_pos d) hs hg he

theorem patches_iff_lattice (hd : 0 < d) :
    Patches d (unitRadius d) ↔ EvenCertificate d (unitRadius d) :=
  ⟨patches_certificate hd (unitRadius_pos d) (lp_unit d hd),
    fun h => (patches_iff_grid hd).mpr (certificate_grid h)⟩

theorem patches_force (hd : 0 < d) (h : Patches d (unitRadius d)) :
    8 ∣ d ∧ ∀ r : ℝ, 0 < r → density d r = ENNReal.ofReal (LP d r) := by
  refine ⟨dense_grid_eight d hd ((patches_iff_grid hd).mp h),?_⟩
  obtain ⟨L,_,_,_,hv,_,hs⟩ := (patches_iff_lattice hd).mp h
  exact fun r hr => (unit_packing_iff d hd r hr).mpr ⟨_,hs,lattice_upper_one L hv⟩

#print axioms one_patch
#print axioms patches_certificate
#print axioms grid_patches
#print axioms certificate_grid
#print axioms patches_iff_grid
#print axioms patches_iff_lattice
#print axioms patches_force

end Sharpness.Packing
