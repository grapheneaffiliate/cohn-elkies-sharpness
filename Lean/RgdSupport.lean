import RgdLower

/-! Uniform estimates pass to every configuration in the support of a sharp stationary law. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem Hits.count (hr : 0 < r) (hs : Separated r S) (hx : Separated r X)
    (hc : Hits T (r/2) X S) : number X T ≤ number S (T+r) := by
  classical
  obtain ⟨s,he,hn⟩ := count_finite hr hx T
  have hm : ∀ x ∈ s, x ∈ X ∧ ‖x‖ < T := fun x h =>
    ⟨(he.subset h).1,by simpa only [mem_ball,dist_zero_right] using (he.subset h).2⟩
  have ha : ∀ x ∈ s, ∃ y ∈ S, dist x y < r/2 :=
    fun x h => hc x (hm x h).1 (hm x h).2
  choose! p hp hd using ha
  have hi : Set.InjOn p (s:Set (Space d)) := by
    intro x hx' y hy' heq
    by_contra ne
    have h := dist_triangle x (p x) y
    rw [heq,dist_comm (p y) y,← heq] at h
    have ht := hd y hy'
    rw [← heq] at ht
    linarith [hx (hm x hx').1 (hm y hy').1 ne, hd x hx']
  rw [← hn,← card_image_of_injOn hi]
  apply count_lower hr hs
  intro x h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  refine ⟨hp y hy,mem_ball.mpr ?_⟩
  rw [dist_zero_right]
  linarith [(hm y hy).2, norm_sub_norm_le (p y) y, dist_comm y (p y),
    dist_eq_norm (p y) y,hd y hy]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}
variable [IsProbabilityMeasure μ]

theorem Supported.lower (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hf : StrictTest r f) (ha : Stationary μ A r 1) (hs : Supported μ A r S)
    (hR : 0 < R) : vol d R ≤ number S (R+(4*(d:ℝ)*r+r)) := by
  obtain ⟨ω,hc,ht,hm⟩ := ((hs.2 (R+4*(d:ℝ)*r) (r/2) (by positivity)
    (by positivity)).and_eventually (ha.complete_ae hd hr hl hf)).exists
  rw [← add_assoc]
  exact (ht.lower hd hr hl hm R).trans (hc.2.count hr hs.1 (ha.sep ω))

theorem Supported.thick (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hf : StrictTest r f) (ha : Stationary μ A r 1) (hs : Supported μ A r S) : Thick r S := by
  refine ⟨hs.1,hs.even hd hr hf ha,?_⟩
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between grid_threshold.2
  have hp : 0 < b := (by positivity : 0 < 1 / Real.sqrt 2).trans hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (count_upper hr hs.1
    (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hb)))
  obtain ⟨R,h1,h2,h3⟩ := ((volume_padding d (4*(d:ℝ)*r+r) (by positivity) hp hb').and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop N))).exists
  have h4 := hN (R+(4*(d:ℝ)*r+r)) (by linarith [show 0 < 4*(d:ℝ)*r+r by positivity])
  rw [one_mul] at h1
  exact h1.not_ge ((hs.lower hd hr hl hf ha h2).trans h4)

theorem Supported.coset (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hf : StrictTest r f) (ha : Stationary μ A r 1) (hs : Supported μ A r S) : UnitCoset r S :=
  (hs.thick hd hr hl hf ha).lattice hd hr hl (hs.closed hd hr hl hf ha)


#print axioms Hits.count
#print axioms Supported.lower
#print axioms Supported.thick
#print axioms Supported.coset
end Sharpness.Packing.Rigidity
