import Sharpness.CEEqualityData
import Sharpness.CEApproxOptimizer
import Sharpness.CERawSpectral
import Sharpness.CEOneBackground

/-! Unweighted Fourier discrepancy in compact parts of the positive spectrum.
Each window uses counting measure against Lebesgue measure on the padded ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology SchwartzMap FourierTransform
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ} {S : Set (Space d)}

def QuietWindows (r : ℝ) (S : Set (Space d)) (f : Space d → ℂ) : Prop :=
  ∀ K : Set (Space d), IsCompact K → K.Nonempty → (∀ w ∈ K, 0 < (𝓕 f w).re) →
  ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d),
    T < R ∧ (s : Set (Space d)) ⊆ S ∧ (∀ x ∈ s, x ∈ ball 0 R) ∧
    (1-ε)*vol d (R+r) < s.card ∧
    (∫ w in K, rawSpectral s (R+r) w) < ε*s.card

theorem quiet_windows (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hs : CoveringPacking r S) (hf : IntegrableOptimizer r f) (ha : ApproxOptimizer r f) :
    QuietWindows r S f := by
  intro K hK hne hk ε hε T
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne hf.contHat.re.continuousOn
  let b := (𝓕 f x).re/2
  have hb : 0 < b := half_pos (hk x hx)
  let η := min (min (1/4) ε) (min b (ε*b/5))
  have hp : 0 < η := by unfold η; positivity
  have hu : η ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη : η ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hηb : η ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : η ≤ ε*b/5 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,hg,hn,hc,hhat⟩ := ha _ hp
  have hlow (w) (hw : w ∈ K) : b ≤ (𝓕 g w).re := by
    have h := hhat w
    rw [dist_comm,dist_eq_norm] at h
    have h' := Complex.re_le_norm (𝓕 f w - 𝓕 g w)
    rw [Complex.sub_re] at h'
    have hm : 2*b ≤ (𝓕 f w).re := by
      rw [show 2*b = (𝓕 f x).re by unfold b;ring]
      exact hmin hw
    linarith
  have hU := within_windows hr hs.sep (by rw [hs.dense,hl,ENNReal.ofReal_one])
  obtain ⟨R,s,hR,hsub,hball,hcard,hwt⟩ := one_background hd hr hl hU hp hu hg hn hc T
  have ht := (raw_spectral_le hg hb s (R+r) hK hlow).2
  refine ⟨R,s,hR,hsub,hball,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hη 1) ENNReal.toReal_nonneg).trans_lt hcard
  apply lt_of_mul_lt_mul_left _ hb.le
  refine (ht.trans_lt hwt).trans_le ?_
  have hh := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) s.card)
  linarith only [hh]

theorem equality_iff_windows (hd : 2 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔
      ∃ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f ∧
        ApproxOptimizer (unitRadius d) f ∧ QuietWindows (unitRadius d) S f := by
  refine ⟨?_,fun ⟨S,f,H,_,_⟩ => (equality_iff_data hd hr).mpr ⟨S,f,H⟩⟩
  intro he
  have hd' : 0 < d := by omega
  have hu := (sharp_iff_unit d hd' r hr).mp he
  have ht := unitRadius_pos d
  have hl := lp_unit d hd'
  obtain ⟨S,hs⟩ := covering_of_unit hd' ht hl hu
  obtain ⟨g,hg,ha⟩ := optimizer_approximable ht hl
  refine ⟨S,g,⟨hs,hg,fun _ hb => hg.unbounded hd ht hl hu hb,?_,?_⟩,
    ha,quiet_windows hd' ht hl hs hg ha⟩
  · intro x hx y hy hne
    exact hg.zeros _ (by rw [← dist_eq_norm];exact hs.sep hx hy hne) (hs.persist _ hx _ hy hne)
  exact joint_of_upper hd' ht hs.sep (by rw [hs.dense,hl,ENNReal.ofReal_one])

#print axioms quiet_windows
#print axioms equality_iff_windows
end Sharpness.Packing
