import ZerTests
import VolSharp
import VolNative

/-! The support and almost-sure assertions at any positive separation. The rank condition is isolated here. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem shape_of_coset (hr : 0 < r) (hd : d = 8 ∨ d = 24) (hi : Identifies d)
    (hc : UnitCoset (unitRadius d) ((unitRadius d/r) • S)) : Shape r S := by
  rw [← radius_unit hd] at hc
  exact hi.shape hr hc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}
variable [IsProbabilityMeasure μ]

theorem VagueStationary.ae_coset (hd : 3 ≤ d) (hr : 0 < r)
    (ha : VagueStationary μ A r (LP d r)) :
    ∀ᵐ ω ∂μ, UnitCoset (unitRadius d) ((unitRadius d/r) • A ω) := by
  have ht := ha.stationary hr
  have h := (eight_and_twenty_four d hd r hr).mp (ht.sharp (by omega) hr)
  obtain ⟨_,hf⟩ := strict_exists h
  have hs := ht.normalized (by omega) hr
  have hu := lp_unit d (by omega)
  have hp := unitRadius_pos d
  filter_upwards [hs.complete_ae (by omega) hp hu hf] with ω hw
  exact hw.1.lattice (by omega) hp hu hw.2

theorem VagueSupport.unit_coset (hd : 3 ≤ d) (hr : 0 < r)
    (ha : VagueStationary μ A r (LP d r)) (hs : VagueSupport μ A r S) :
    (d = 8 ∨ d = 24) ∧ UnitCoset (unitRadius d) ((unitRadius d/r) • S) :=
  (hs.supported hr ha).conclusion hd hr (ha.stationary hr)

/-- An explicit non-rigidity control at each of the two sharp dimensions. -/
theorem counterexample (h : d = 8 ∨ d = 24) (hr : 0 < r) :
    ∃ S : Set (Space d), Separated r S ∧ upper S = ENNReal.ofReal (LP d r) ∧
      ¬ Shape r S ∧ ¬ PeriodLattice S ∧ ¬ Volume.Realized r (LP d r) S := by
  have hd : 3 ≤ d := by omega
  have hbase : 0 < unitRadius d := unitRadius_pos d
  obtain ⟨f,hf⟩ := strict_exists h
  obtain ⟨X,hx,hu',hg⟩ := off_grid_maximizer d (by omega) _ hbase
  have hu1 : upper X = 1 := by
    rw [hu',← radius_unit h,(MagicBridge.units h).2]
  refine ⟨(r/unitRadius d) • X,separated_scale hbase hr hx,?_,?_,?_,?_⟩
  · rw [upper_scale _ (div_pos hr hbase),hu1,mul_one,← inv_pow,inv_div,lp_eq_pow d (by omega) r hr]
  · rw [← radius_unit h]
    intro hS
    exact hg ((hS.restore hr).grid h)
  · intro hS
    have hp := hS.repeats.scale (div_pos hbase hr)
    rw [smul_smul,show unitRadius d/r * (r/unitRadius d) = 1 by field_simp,one_smul] at hp
    exact hg (even_repeats (by omega) hbase hf hx hp hu1)
  · rintro ⟨ν,B,hν,hB,hS⟩
    have hs' := (hS.supported hr hB).scale hr hbase
    rw [smul_smul,show unitRadius d/r * (r/unitRadius d) = 1 by field_simp,one_smul] at hs'
    exact hg (hs'.even (by omega) hbase hf ((hB.stationary hr).normalized (by omega) hr))


#print axioms shape_of_coset
#print axioms VagueStationary.ae_coset
#print axioms VagueSupport.unit_coset
#print axioms counterexample
end Sharpness.Packing.Rigidity
