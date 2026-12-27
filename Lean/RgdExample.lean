import RgdMean

/-! A uniform shift of a unit-covolume lattice is a stationary probability law, with every translate in its vague support. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}

variable {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
variable {F : Set (Space d)} {P : Set (Space d) → Prop}

theorem orbit_positive (hF : IsAddFundamentalDomain L F volume)
    (hs : Separated r (L : Set (Space d))) (ho : LocalOpen r P)
    (hp : P (orbit (L : Set (Space d)) x)) :
    0 < volume.restrict F {ω | P (orbit (L : Set (Space d)) ω)} := by
  let B := {ω | P (orbit (L : Set (Space d)) ω)}
  have hb : IsOpen B := orbit_open hs ho
  have hall : 0 < volume B := hb.measure_pos volume ⟨x,hp⟩
  have : MeasurableVAdd L (Space d) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space d))
  have : VAddInvariantMeasure L (Space d) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
  have hinv (g : L) : g +ᵥ B = B := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change P (orbit (L : Set (Space d)) (g +ᵥ z))
      rwa [orbit_period]
    intro hy
    refine ⟨(-g) +ᵥ y,?_,vadd_neg_vadd g y⟩
    change P (orbit (L : Set (Space d)) ((-g) +ᵥ y))
    rwa [orbit_period]
  rw [Measure.restrict_apply hb.measurableSet]
  change 0 < volume (B ∩ F)
  by_contra! hz
  rw [hF.measure_eq_tsum B] at hall
  simp [hinv,nonpos_iff_eq_zero.mp hz] at hall

theorem shifted_stationary (hF : IsAddFundamentalDomain L F volume)
    (hr : 0 < r) (hs : Separated r (L : Set (Space d))) :
    VagueStationary (volume.restrict F) (orbit (L : Set (Space d))) r 1 := by
  apply (stationary_iff hr).mpr
  refine ⟨fun x => viewed_sep hs (-x),?_,fun _ ho z => orbit_invariant hF hs ho z⟩
  intro R _
  rw [one_mul]
  exact orbit_intensity hF hr hs R

theorem shifted_support (hF : IsAddFundamentalDomain L F volume)
    (hr : 0 < r) (hs : Separated r (L : Set (Space d))) (x : Space d) :
    VagueSupport (volume.restrict F) (orbit (L : Set (Space d))) r (orbit (L : Set (Space d)) x) :=
  ⟨viewed_sep hs (-x),fun _ ho hp => orbit_positive hF hs (ho.matching hr) hp⟩

theorem lattice_stationary (hr : 0 < r) (hs : Separated r (L : Set (Space d)))
    (hv : ZLattice.covolume L volume = 1) :
    ∃ μ : Measure (Space d), IsProbabilityMeasure μ ∧
      VagueStationary μ (orbit (L : Set (Space d))) r 1 ∧
      VagueSupport μ (orbit (L : Set (Space d))) r (L : Set (Space d)) := by
  let b := Module.Free.chooseBasis ℤ L
  let D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hD : IsAddFundamentalDomain L D volume := ZLattice.isAddFundamentalDomain b volume
  refine ⟨volume.restrict D,⟨?_⟩,shifted_stationary hD hr hs,?_⟩
  · rw [Measure.restrict_apply_univ]
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hD] at hv
    exact (ENNReal.toReal_eq_one_iff _).mp hv
  simpa only [orbit_zero] using shifted_support hD hr hs 0


#print axioms orbit_positive
#print axioms shifted_stationary
#print axioms shifted_support
#print axioms lattice_stationary
end Sharpness.Packing.Rigidity
