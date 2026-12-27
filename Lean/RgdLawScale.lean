import RgdScale

/-! Transfer stationarity and every support element to the unit-intensity scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}

theorem Stationary.scale (hr : 0 < r) (hb : 0 < b)
    (ha : Stationary μ A r ((b/r)^d)) : Stationary μ (fun ω => (b/r) • A ω) b 1 := by
  have hp := div_pos hb hr
  refine ⟨fun ω => separated_scale hr hb (ha.sep ω),?_,?_⟩
  · intro R hR
    obtain ⟨T,hT,rfl⟩ : ∃ T : ℝ, 0 < T ∧ R = (b/r)*T :=
      ⟨R/(b/r),by positivity,(mul_div_cancel₀ R hp.ne').symm⟩
    simp_rw [count_scale _ hp,ha.intensity T hT,vol_scale d hp,one_mul]
  intro P ho z
  obtain ⟨w,rfl⟩ : ∃ w, z = (b/r) • w := ⟨(b/r)⁻¹ • z,(smul_inv_smul₀ hp.ne' z).symm⟩
  simp_rw [viewed_scale]
  exact ha.invariant _ (ho.scale hr hb) w

theorem Supported.scale (hr : 0 < r) (hb : 0 < b)
    (hs : Supported μ A r S) : Supported μ (fun ω => (b/r) • A ω) b ((b/r) • S) := by
  refine ⟨separated_scale hr hb hs.1,fun R ε hR hε => ?_⟩
  exact (hs.2 (R/(b/r)) (ε/(b/r)) (by positivity) (by positivity)).mono
    fun _ hc => hc.scale (by positivity)

theorem Stationary.normalized (hd : 0 < d) (hr : 0 < r)
    (ha : Stationary μ A r (LP d r)) :
    Stationary μ (fun ω => (unitRadius d/r) • A ω) (unitRadius d) 1 := by
  rw [lp_eq_pow d hd r hr] at ha
  exact ha.scale hr (unitRadius_pos d)

variable [IsProbabilityMeasure μ]

theorem Supported.normalized_coset (hd : 0 < d) (hr : 0 < r) (hf : StrictTest (unitRadius d) f)
    (ha : Stationary μ A r (LP d r)) (hs : Supported μ A r S) :
    UnitCoset (unitRadius d) ((unitRadius d/r) • S) :=
  (hs.scale hr (unitRadius_pos d)).coset hd (unitRadius_pos d) (lp_unit d hd) hf
    (ha.normalized hd hr)

theorem Repeats.sharp (hd : 0 < d) (hr : 0 < r) (hs : Separated r S)
    (hu : upper S = ENNReal.ofReal (LP d r)) : density d r = ENNReal.ofReal (LP d r) :=
  (cohn_elkies d hd r hr).antisymm <| hu.ge.trans (le_iSup₂_of_le S hs le_rfl)

theorem Repeats.normalized_coset (hd : 0 < d) (hr : 0 < r) (hf : StrictTest (unitRadius d) f)
    (hs : Separated r S) (hp : Repeats S) (hu : upper S = ENNReal.ofReal (LP d r)) :
    UnitCoset (unitRadius d) ((unitRadius d/r) • S) := by
  have hu' := unitRadius_pos d
  have ha := div_pos hu' hr
  apply repeats_coset hd hu' (lp_unit d hd) hf (separated_scale hr hu' hs) (hp.scale ha)
  rw [upper_scale S ha,hu,lp_eq_pow d hd r hr,← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (pow_pos ha d).ne',ENNReal.ofReal_one]


#print axioms Stationary.scale
#print axioms Supported.scale
#print axioms Stationary.normalized
#print axioms Supported.normalized_coset
#print axioms Repeats.sharp
#print axioms Repeats.normalized_coset
end Sharpness.Packing.Rigidity
