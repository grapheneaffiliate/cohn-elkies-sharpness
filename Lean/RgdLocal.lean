import RgdCount

/-! Uniformly separated configurations, their local neighborhoods, and stationary probability laws. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


/-- Every point in the test window has a nearby partner. The partner may lie just outside. -/
def Hits (R ε : ℝ) (S X : Set (Space d)) : Prop :=
  ∀ x ∈ S, ‖x‖ < R → ∃ y ∈ X, dist x y < ε

def Close (R ε : ℝ) (S X : Set (Space d)) : Prop :=
  Hits R ε S X ∧ Hits R ε X S

def LocalOpen (r : ℝ) (P : Set (Space d) → Prop) : Prop :=
  ∀ S, Separated r S → P S → ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧
    ∀ X, Separated r X → Close R ε S X → P X

/-- Configuration in coordinates relative to a new origin. -/
def viewed (z : Space d) (S : Set (Space d)) : Set (Space d) := {y | y + z ∈ S}

theorem mem_viewed : x ∈ viewed z S ↔ x + z ∈ S := Iff.rfl

theorem relative (hx : x ∈ S) (z : Space d) : x-z ∈ viewed z S := by
  simpa only [mem_viewed,sub_add_cancel] using hx

theorem viewed_zero (S : Set (Space d)) : viewed 0 S = S := by ext; simp [mem_viewed]

theorem viewed_sep (hs : Separated r S) (z : Space d) : Separated r (viewed z S) := by
  intro x hx y hy hxy
  have h := hs (mem_viewed.mp hx) (mem_viewed.mp hy) (by simpa)
  simpa only [dist_add_right] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}

/-- Stationarity on the local topology. The intensity is specified by expectations of counts
of balls. All samples take values in the space of separated configurations. -/
structure Stationary (μ : Measure Ω) (A : Ω → Set (Space d)) (r D : ℝ) : Prop where
  sep : ∀ ω, Separated r (A ω)
  intensity : ∀ R : ℝ, 0 < R → (∫ ω, number (A ω) R ∂μ) = D * vol d R
  invariant : ∀ P : Set (Space d) → Prop, LocalOpen r P → ∀ z : Space d,
    MeasurableSet {ω | P (viewed z (A ω))} ∧
      μ {ω | P (viewed z (A ω))} = μ {ω | P (A ω)}

/-- Every two-sided local neighborhood meets every event of full measure. -/
def Supported (μ : Measure Ω) (A : Ω → Set (Space d)) (r : ℝ) (S : Set (Space d)) : Prop :=
  Separated r S ∧ ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ᶠ ω in ae μ, Close R ε S (A ω)

theorem Supported.positive (ha : Stationary μ A r D) (hs : Supported μ A r S)
    {P : Set (Space d) → Prop} (ho : LocalOpen r P) (hp : P S) :
    0 < μ {ω | P (A ω)} := by
  obtain ⟨R,ε,hR,hε,h⟩ := ho S hs.1 hp
  apply pos_iff_ne_zero.mpr
  intro hz
  have hn : ∀ᵐ ω ∂μ, ¬ P (A ω) := by simpa [ae_iff] using hz
  obtain ⟨ω,hw,hw'⟩ := ((hs.2 R ε hR hε).and_eventually hn).exists
  exact hw' (h _ (ha.sep ω) hw)

theorem Stationary.integrable (ha : Stationary μ A r D) (hD : 0 < D) (hR : 0 < R) :
    Integrable (fun ω => number (A ω) R) μ := by
  by_contra h
  have hn := ha.intensity R hR
  rw [integral_undef h] at hn
  exact (mul_pos hD (volume_pos d hR)).ne hn


#print axioms mem_viewed
#print axioms relative
#print axioms viewed_zero
#print axioms viewed_sep
#print axioms Supported.positive
#print axioms Stationary.integrable
end Sharpness.Packing.Rigidity
