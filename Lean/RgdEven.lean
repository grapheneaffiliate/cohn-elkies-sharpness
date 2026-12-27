import RgdCharge

/-! Even squared distances in the law and on its full topological support. -/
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
variable [IsProbabilityMeasure μ]

theorem Stationary.even_ae (hd : 0 < d) (hr : 0 < r) (hf : StrictTest r f)
    (ha : Stationary μ A r 1) : ∀ᵐ ω ∂μ, SquaredGrid 2 (A ω) := by
  have h (m n : ℕ) : ∀ᵐ ω ∂μ, ¬BadPair f (m+1) (1/(n+1)) (A ω) :=
    (pair_charge hd hr hf (by positivity) (by positivity)).excluded ha
      (ae_of_all μ ha.sep) (pair_open (by positivity))
  exact (ae_all_iff.mpr fun m => ae_all_iff.mpr (h m)).mono
    fun ω hω => hf.even (ha.sep ω) hω

theorem Supported.even (hd : 0 < d) (hr : 0 < r) (hf : StrictTest r f)
    (ha : Stationary μ A r 1) (hs : Supported μ A r S) : SquaredGrid 2 S :=
  hf.even hs.1 fun _ _ => (pair_charge hd hr hf (by positivity) (by positivity)).off_support ha
    (ae_of_all μ ha.sep) (pair_open (by positivity)) hs

def Thick (r : ℝ) (S : Set (Space d)) : Prop :=
  Separated r S ∧ SquaredGrid 2 S ∧ ENNReal.ofReal (1 / Real.sqrt 2) < upper S

theorem Stationary.thick (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (hf : StrictTest r f)
    (ha : Stationary μ A r 1) : ∀ᵐ ω ∂μ, Thick r (A ω) := by
  obtain ⟨b,hb,hb'⟩ := exists_between grid_threshold.2
  have h : Stationary μ A r (LP d r) := hl.symm ▸ ha
  filter_upwards [ha.even_ae hd hr hf,h.high hd hr (hb'.trans_eq hl.symm)] with ω he hu
  exact ⟨ha.sep ω,he,lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
    ((by positivity : 0 < 1 / Real.sqrt 2).trans hb)).mpr hb) hu⟩


#print axioms Stationary.even_ae
#print axioms Supported.even
#print axioms Stationary.thick
end Sharpness.Packing.Rigidity
