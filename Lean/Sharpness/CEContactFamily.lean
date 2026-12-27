import Sharpness.CENearFull
import Sharpness.CEFullLimit
import Sharpness.CEStrictPeak
import Sharpness.CEInteriorContacts

/-! Equality forces exact local potential inequalities and enclosing
minimum-distance contacts. All radii use the same optimizing function. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Metric Filter MeasureTheory
open scoped RealInnerProductSpace FourierTransform
namespace Sharpness.Packing
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ}

structure ContactPatch (r R a : ℝ) (f : Space d → ℂ) (s : Finset (Space d)) : Prop where
  enclosed : ∀ x ∈ s, x ∈ closedBall 0 R
  many : a * vol d R < s.card
  sep : Separated r (s : Set (Space d))
  persist : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Persistent r (x-y)
  zeros : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f (x-y) = 0
  lower : ∀ z ∈ ball (0 : Space d) (R-r), 1 ≤ ∑ x ∈ s, (f (z-x)).re
  cover : ∀ z ∈ ball (0 : Space d) (R-r), ∃ x ∈ s, dist z x < r
  surrounds : ∀ x ∈ s, x ∈ ball (0 : Space d) (R-r) →
    ∀ v : Space d, v ≠ 0 → ∃ y ∈ s, dist x y = r ∧ 0 < ⟪v,y-x⟫

def ContactFamily (r : ℝ) (f : Space d → ℂ) : Prop :=
  ∀ R a : ℝ, 0 < R → 0 < a → a < 1 → ∃ s : Finset (Space d), ContactPatch r R a f s

theorem contact_family (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    {U : Set (Space d)} (hs : CoveringPacking r U)
    (hf : IntegrableOptimizer r f) (ha' : DualApprox r f) : ContactFamily r f := by
  intro R a hR ha ha1
  obtain ⟨s,hb,hn,hp,hf'⟩ := full_limit hr hf.cont
    (fun _ hδ => near_full hd hr hR hl hs hf ha' ha ha1 hδ)
  have hsep : Separated r (s : Set (Space d)) :=
    fun _ hx _ hy hne => (hp _ hx _ hy hne).1
  refine ⟨s,hb,hn,hsep,fun x hx y hy hne => (hp x hx y hy hne).2,?_,hf',?_,?_⟩
  · intro x hx y hy hne
    exact hf.zeros _ (by rw [← dist_eq_norm]; exact hsep hx hy hne) (hp x hx y hy hne).2
  · intro z hz
    by_contra! he
    have hu : (∑ x ∈ s, (f (z-x)).re) ≤ 0 := Finset.sum_nonpos fun x hx =>
      hf.tail _ (by rw [← dist_eq_norm]; exact he _ hx)
    exact one_pos.not_ge ((hf' z hz).trans hu)
  · intro x hx hi v hv
    exact inward_contact hr hf (fun _ hw => hf.strict_peak hr hw) hsep hf' hx hi hv

theorem equality_iff_contacts (hd : 2 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔
      ∃ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f ∧
        DualApprox (unitRadius d) f ∧ QuietWindows (unitRadius d) S f ∧
        ContactFamily (unitRadius d) f := by
  refine ⟨?_, fun ⟨S,g,h,_,_,_⟩ => (equality_iff_data hd hr).mpr ⟨S,g,h⟩⟩
  intro he
  have hd' : 0 < d := by omega
  have hu := (sharp_iff_unit d hd' r hr).mp he
  have ht := unitRadius_pos d
  have hl := lp_unit d hd'
  obtain ⟨S,hs⟩ := covering_of_unit hd' ht hl hu
  obtain ⟨g,hg,ha⟩ := dual_approx ht hl
  refine ⟨S,g,⟨hs,hg,fun _ hb => hg.unbounded hd ht hl hu hb,?_,?_⟩,
    ha,quiet_windows hd' ht hl hs hg ha.approx,contact_family hd' ht hl hs hg ha⟩
  · intro x hx y hy hne
    exact hg.zeros _ (by rw [← dist_eq_norm];exact hs.sep hx hy hne) (hs.persist _ hx _ hy hne)
  exact joint_of_upper hd' ht hs.sep (by rw [hs.dense,hl,ENNReal.ofReal_one])

#print axioms contact_family
#print axioms equality_iff_contacts
end Sharpness.Packing
