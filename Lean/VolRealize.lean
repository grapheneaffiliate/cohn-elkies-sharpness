import VolCopies

/-! Every translate and orthogonal image at every scale belongs to the support of a stationary law. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def Realized (r D : ℝ) (S : Set (Space d)) : Prop :=
  ∃ (μ : Measure (Space d)) (A : Space d → Set (Space d)), IsProbabilityMeasure μ ∧
    VagueStationary μ A r D ∧ VagueSupport μ A r S

theorem copy_realized (hd : d = 8 ∨ d = 24) (hr : 0 < r) (hs : Shape r S) :
    Realized r ((radius d/r)^d) S := by
  obtain ⟨L,_,_,w,hv,hsep,rfl⟩ := copy_lattice hd hr hs
  let b := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  let μ := volume.restrict F
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF] at hv
    exact (Measure.restrict_apply_univ _).trans ((ENNReal.toReal_eq_one_iff _).mp hv)
  have hp := radius_pos d
  have ha := (shifted_stationary hF hp hsep).stationary hp
  have hc := (support_iff hp ha).mp (shifted_support hF hp hsep w)
  have hb := scale_stationary hp hr ha
  exact ⟨μ,_,hμ,(stationary_iff hr).mpr hb,(support_iff hr hb).mpr (hc.scale hp hr)⟩

theorem scaled_model_shape (d : ℕ) (r : ℝ) :
    Shape r ((r/radius d) • (model d : Set (Space d))) := by
  refine ⟨0,LinearIsometryEquiv.refl ℝ _,?_⟩
  simp only [zero_add]
  rfl

theorem witnesses (hd : d = 8 ∨ d = 24) (hr : 0 < r) :
    let S := (r/radius d) • (model d : Set (Space d))
    Separated r S ∧ PeriodLattice S ∧ upper S = ENNReal.ofReal ((radius d/r)^d) ∧
      Realized r ((radius d/r)^d) S ∧ ∃ x ∈ S, ∃ y ∈ S, dist x y = r := by
  have hs := scaled_model_shape d r
  obtain ⟨hsep,hp,hu⟩ := copy_optimal hd hr hs
  exact ⟨hsep,hp,hu,copy_realized hd hr hs,(hs.minimum hr hd).2⟩


#print axioms copy_realized
#print axioms scaled_model_shape
#print axioms witnesses
end Sharpness.Packing.Volume
