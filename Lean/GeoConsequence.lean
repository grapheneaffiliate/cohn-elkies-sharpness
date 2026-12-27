import GeoBalance
import Sharpness.CEJointContacts
import SosExact

/-! Unconditional consequences of equality for separated-set density. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

structure ContactGeometry (r : ℝ) (f : Space d → ℂ) (δ : ℝ) : Prop where
  positive : 0 < δ
  opt : IntegrableOptimizer r f
  approx : DualApprox r f
  simple : SimpleContact r f
  family : ContactFamily r f
  joint : JointContacts r f
  gap : ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s → Gap r δ s
  balanced : ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
    ∀ x ∈ s, x ∈ ball (0 : Space d) (R-r) → ∑ y ∈ contacts r s x, (x-y) = 0
  inward : ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
    ∀ x ∈ s, x ∈ ball (0 : Space d) (R-r-δ) → ∀ u : Space d, ‖u‖ = 1 →
    ∃ y ∈ s, dist x y = r ∧ δ/2 < ⟪u,y-x⟫

theorem contact_geometry (hd : 5 ≤ d) (hr : 0 < r) (he : density d r = 1)
    (hf : IntegrableOptimizer r f) (ha : DualApprox r f) (hc : ContactFamily r f) :
    ∃ δ : ℝ, ContactGeometry r f δ := by
  have hd' : 0 < d := by omega
  have h := simple hd hr he hf ha
  obtain ⟨δ,hδ,hg⟩ := h.uniform_gap
  refine ⟨δ,hδ,hf,ha,h,hc,joint_contacts hd' hr hf ha.approx hc,hg,?_,?_⟩
  · exact fun _ _ _ p _ hx hi => p.balance hd' hr hf h hx hi
  · exact fun _ _ _ p _ hx hi _ hu => p.progress hδ hr hf (hg _ _ _ p) hx hi hu

theorem sharp_contact_geometry (hd : 3 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔
      5 ≤ d ∧ ∃ (S : Set (Space d)) (f : Space d → ℂ) (δ : ℝ),
        EqualityData (unitRadius d) S f ∧ QuietWindows (unitRadius d) S f ∧
        ContactGeometry (unitRadius d) f δ := by
  constructor
  · intro h
    obtain ⟨S,f,hf,ha,hq,hc⟩ := (equality_iff_contacts (by omega) hr).mp h
    have hd' := five_le_of_sharp hd hr h
    have hu := (sharp_iff_unit d (by omega) r hr).mp h
    obtain ⟨δ,hδ⟩ := contact_geometry hd' (unitRadius_pos d) hu hf.optimizer ha hc
    exact ⟨hd',S,f,δ,hf,hq,hδ⟩
  · rintro ⟨_,S,f,_,hf,_,_⟩
    exact (equality_iff_data (by omega) hr).mpr ⟨S,f,hf⟩

#print axioms contact_geometry
#print axioms sharp_contact_geometry
end Sharpness.Packing
