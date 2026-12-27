import LeechIdentity
import ZerRigidity

/-! Rigidity and its converse on periodic packings and on the support of stationary laws. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem Repeats.rigid (hd : 3 ≤ d) (hr : 0 < r) (hs : Separated r S)
    (hp : Repeats S) (hu : upper S = ENNReal.ofReal (LP d r)) :
    (d = 8 ∨ d = 24) ∧ Shape r S := by
  obtain ⟨h,hc⟩ := hp.conclusion hd hr hs hu
  exact ⟨h,shape_of_coset hr h (identifies h) hc⟩

theorem periodic_characterization (hd : 3 ≤ d) (hr : 0 < r) (S : Set (Space d)) :
    (Separated r S ∧ PeriodLattice S ∧ upper S = ENNReal.ofReal (LP d r)) ↔
    ((d = 8 ∨ d = 24) ∧ Shape r S) := by
  refine ⟨fun h => h.2.1.repeats.rigid hd hr h.1 h.2.2,?_⟩
  rintro ⟨h,hS⟩
  obtain ⟨hs,hp,hu,_⟩ := Volume.copies h hr hS
  exact ⟨hs,hp,hu⟩

theorem physical_periodic (hd : 3 ≤ d) (P : PeriodicSpherePacking d) :
    P.density = Volume.bound d P.separation ↔
      (d = 8 ∨ d = 24) ∧ Shape P.separation P.centers := by
  have hr := P.separation_pos
  have hs := Volume.packing_sep P.toSpherePacking
  have hp := Volume.packing_period P
  rw [Volume.packing_fraction,Volume.fraction_eq hr hs,Volume.bound,Volume.ball_cancel d hr,
    ← periodic_characterization hd hr P.centers,and_iff_right hs,and_iff_right hp]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}
variable [IsProbabilityMeasure μ]

theorem VagueSupport.rigid (hd : 3 ≤ d) (hr : 0 < r)
    (ha : VagueStationary μ A r (LP d r)) (hs : VagueSupport μ A r S) :
    (d = 8 ∨ d = 24) ∧ Shape r S := by
  obtain ⟨h,hc⟩ := hs.unit_coset hd hr ha
  exact ⟨h,shape_of_coset hr h (identifies h) hc⟩

theorem VagueStationary.rigid_ae (hd : 3 ≤ d) (hr : 0 < r)
    (ha : VagueStationary μ A r (LP d r)) : ∀ᵐ ω ∂μ, Shape r (A ω) := by
  have h := (eight_and_twenty_four d hd r hr).mp ((ha.stationary hr).sharp (by omega) hr)
  exact (ha.ae_coset hd hr).mono fun _ hw => shape_of_coset hr h (identifies h) hw

theorem stationary_characterization (hd : 3 ≤ d) (hr : 0 < r) (S : Set (Space d)) :
    Volume.Realized r (LP d r) S ↔ ((d = 8 ∨ d = 24) ∧ Shape r S) := by
  constructor
  · rintro ⟨ν,B,hν,ha,hs⟩
    exact hs.rigid hd hr ha
  rintro ⟨h,hS⟩
  exact (Volume.copies h hr hS).2.2.2.1


#print axioms Repeats.rigid
#print axioms periodic_characterization
#print axioms physical_periodic
#print axioms VagueSupport.rigid
#print axioms VagueStationary.rigid_ae
#print axioms stationary_characterization
end Sharpness.Packing.Rigidity
