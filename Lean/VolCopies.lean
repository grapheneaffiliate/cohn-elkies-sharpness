import VolOrbit

/-! Every copy of a model is a dilation of a translate of a unit-covolume lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem copy_lattice (hd : d = 8 ∨ d = 24) (hr : 0 < r) (hs : Shape r S) :
    ∃ (L : Submodule ℤ (Space d)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (w : Space d), ZLattice.covolume L volume = 1 ∧
      Separated (radius d) (L : Set (Space d)) ∧
      S = (r/radius d) • orbit (L : Set (Space d)) w := by
  obtain ⟨_,_,hv,hsep,_⟩ := model_data hd
  obtain ⟨z,e,he⟩ := hs
  let u := e.symm.toContinuousLinearEquiv
  let L := ZLattice.comap ℝ (model d) u.toLinearMap
  have hL : (L : Set (Space d)) = e '' (model d : Set (Space d)) := by
    rw [show L = ZLattice.comap ℝ (model d) u.toLinearMap from rfl,ZLattice.coe_comap]
    exact (u.image_symm_eq_preimage _).symm
  let a := r / radius d
  have ha := div_pos hr (radius_pos d)
  refine ⟨L,inferInstance,inferInstance,a⁻¹ • z,?_,?_,?_⟩
  · exact (ZLattice.covolume_comap (model d) volume volume (e := u)
      e.symm.measurePreserving).trans hv
  · rw [hL]
    apply Set.Pairwise.image
    intro x hx y hy hxy
    exact (hsep hx hy hxy).trans_eq (e.isometry.dist_eq _ _).symm
  rw [he,hL]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨a⁻¹ • z + e x,mem_orbit.mpr ?_,?_⟩
    · rw [add_sub_cancel_left]
      exact ⟨x,hx,rfl⟩
    change a • (a⁻¹ • z + e x) = z + a • e x
    rw [smul_add,smul_inv_smul₀ ha.ne']
  rintro ⟨x,hx,rfl⟩
  obtain ⟨v,hv',hv''⟩ := mem_orbit.mp hx
  refine ⟨v,hv',?_⟩
  change z + a • e v = a • x
  rw [hv'',smul_sub,smul_inv_smul₀ ha.ne',add_sub_cancel]

theorem copy_optimal (hd : d = 8 ∨ d = 24) (hr : 0 < r) (hs : Shape r S) :
    Separated r S ∧ PeriodLattice S ∧
      upper S = ENNReal.ofReal ((radius d/r)^d) := by
  refine ⟨(hs.minimum hr hd).1,?_⟩
  obtain ⟨L,_,_,w,hv,_,rfl⟩ := copy_lattice hd hr hs
  have ha := div_pos hr (radius_pos d)
  refine ⟨period_scale ha (period_orbit L w),?_⟩
  rw [upper_scale _ ha,upper_orbit,lattice_upper_one _ hv,mul_one,← inv_pow,inv_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}

theorem scale_stationary (hr : 0 < r) (hb : 0 < b)
    (ha : Stationary μ A r 1) : Stationary μ (fun ω => (b/r) • A ω) b ((r/b)^d) := by
  have hp := div_pos hb hr
  refine ⟨fun ω => separated_scale hr hb (ha.sep ω),?_,?_⟩
  · intro R hR
    obtain ⟨T,hT,rfl⟩ : ∃ T : ℝ, 0 < T ∧ R = (b/r)*T :=
      ⟨R/(b/r),by positivity,(mul_div_cancel₀ R hp.ne').symm⟩
    simp_rw [count_scale _ hp,ha.intensity T hT,vol_scale d hp]
    rw [← mul_assoc,← mul_pow,show (r/b)*(b/r) = 1 by field_simp,one_pow]
  intro P ho z
  obtain ⟨w,rfl⟩ : ∃ w, z = (b/r) • w := ⟨(b/r)⁻¹ • z,(smul_inv_smul₀ hp.ne' z).symm⟩
  simp_rw [viewed_scale]
  exact ha.invariant _ (ho.scale hr hb) w


#print axioms copy_lattice
#print axioms copy_optimal
#print axioms scale_stationary
end Sharpness.Packing.Volume
