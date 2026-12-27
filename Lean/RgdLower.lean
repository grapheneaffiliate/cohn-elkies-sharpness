import RgdCoset

/-! A uniform lower count for all full cosets of a dense even grid, independent of the chosen translate. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


open ZSpan

theorem small_anchor (b : Module.Basis (Fin d) ℝ (Space d)) (z : Space d)
    (hb : ∀ i, b i ∈ hullZ S ∧ ‖b i‖ < 2*r)
    (h : ∀ x, x ∈ S ↔ x-z ∈ hullZ S) :
    ∃ w ∈ S, ‖w‖ ≤ 2*(d:ℝ)*r := by
  refine ⟨fract b z,(h _).mpr ?_,?_⟩
  · rw [fract,sub_right_comm,sub_self,zero_sub]
    have hs : Submodule.span ℤ (Set.range b) ≤ hullZ S :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact (hb i).1)
    exact (hullZ S).neg_mem (hs (ZSpan.floor b z).property)
  calc
    _ ≤ _ := norm_fract_le b z
    _ ≤ ∑ _ : Fin d, 2*r := sum_le_sum fun i _ => (hb i).2.le
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem lattice_lower {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    (hv : ZLattice.covolume L volume = 1) (hs : Separated r (L : Set (Space d)))
    (hr : 0 < r) (b : Module.Basis (Fin d) ℝ (Space d))
    (hb : ∀ i, b i ∈ L ∧ ‖b i‖ < 2*r) (R : ℝ) :
    vol d R ≤ number (L : Set (Space d)) (R+2*(d:ℝ)*r) := by
  obtain ⟨F,hF,hsub⟩ := small_fundamental_domain L b (fun i => (hb i).1) (fun i => (hb i).2.le)
  have hvol : volume F = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF] at hv
    exact (ENNReal.toReal_eq_one_iff _).mp hv
  have h := lattice_window_lower L F hF
    (a := 2*(d:ℝ)*r) (fun _ hy => by simpa [mem_closedBall] using hsub hy) (R+2*(d:ℝ)*r)
  obtain ⟨s,he,hn⟩ := count_finite hr hs (R+2*(d:ℝ)*r)
  rw [add_sub_cancel_right,hvol,mul_one,← he,Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe] at h
  simpa only [vol,ENNReal.toReal_natCast,hn] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h

theorem Thick.lower (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hs : Thick r S) (hc : ClosedTriples S) (R : ℝ) :
    vol d R ≤ number S (R+4*(d:ℝ)*r) := by
  classical
  obtain ⟨z,hz⟩ := hs.nonempty
  obtain ⟨ht,hlat,_,hv,he,hmin⟩ := grid_structure hd hr hs.1 hs.2.2 hl hs.2.1
  have hlow : ENNReal.ofReal (LP d r / 2) < upper S := by
    rw [hl]
    exact (ENNReal.ofReal_le_ofReal (show 1/2 ≤ 1/√2 by
      linarith [grid_threshold.1])).trans_lt hs.2.2
  obtain ⟨b,hb⟩ := short_basis (short_span hd hr hs.1 hlow)
  obtain ⟨w,hw,hw'⟩ := small_anchor b z hb (coset_eq hc he hz)
  have hsep : Separated r (hullZ S : Set (Space d)) := by
    intro x hx y hy hn
    rw [dist_eq_norm]
    exact hmin _ ((hullZ S).sub_mem hx hy) (sub_ne_zero.mpr hn)
  have h := lattice_lower hv hsep hr b hb R
  obtain ⟨s,he',hn⟩ := count_finite hr hsep (R+2*(d:ℝ)*r)
  let p (x : Space d) := x + w
  have hi : Set.InjOn p (s:Set (Space d)) := fun _ _ _ _ => add_right_cancel
  rw [← hn,← card_image_of_injOn hi] at h
  apply h.trans
  apply count_lower hr hs.1
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hy1,hy2⟩ := he'.subset hy
  refine ⟨(coset_eq hc he hw _).mpr (by unfold p; rw [add_sub_cancel_right]; exact hy1),?_⟩
  rw [mem_ball,dist_zero_right] at hy2 ⊢
  unfold p
  linarith [norm_add_le y w]


#print axioms small_anchor
#print axioms lattice_lower
#print axioms Thick.lower
end Sharpness.Packing.Rigidity
