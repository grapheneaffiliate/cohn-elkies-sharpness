import RgdCount
import Sharpness.CEAugment

/-! Positive frequency of well separated test origins in any relatively dense set. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def DenseOrigins (P : Set (Space d)) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ x : Space d, ∃ z ∈ P, dist x z < M

theorem all_dense (d : ℕ) : DenseOrigins (Set.univ : Set (Space d)) :=
  ⟨1,one_pos,fun x => ⟨x,Set.mem_univ x,by simp⟩⟩

theorem lattice_dense (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    DenseOrigins (L : Set (Space d)) := by
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp
    (show Bornology.IsBounded (ZSpan.fundamentalDomain B) from ZSpan.fundamentalDomain_isBounded _)
  refine ⟨max M 0+1,by positivity,fun x => ?_⟩
  refine ⟨(ZSpan.floor B x).val,?_,?_⟩
  · exact (show Submodule.span ℤ (Set.range B) ≤ L from (b.ofZLatticeBasis_span ℝ L).le)
      (ZSpan.floor B x).property
  rw [dist_eq_norm]
  exact (hM _ (ZSpan.fract_mem_fundamentalDomain B x)).trans_lt
    (lt_add_of_le_of_pos (le_max_left _ _) one_pos)

theorem cover_vol (h : ball (0 : Space d) R ⊆ ⋃ x ∈ t, ball x a) :
    vol d R ≤ t.card * vol d a := by
  have hfin : volume (⋃ x ∈ t, ball x a) ≠ ∞ :=
    (measure_biUnion_finset_le t (fun x => ball x a)).trans_lt
      (ENNReal.sum_lt_top.mpr (fun _ _ => measure_ball_lt_top)) |>.ne
  have hm := (measureReal_mono h hfin).trans
    (measureReal_biUnion_finset_le t (fun x => ball x a))
  have hv (x : Space d) : volume.real (ball x a) = vol d a :=
    congrArg ENNReal.toReal (Measure.addHaar_ball_center volume x a)
  simp only [hv,sum_const,nsmul_eq_mul] at hm
  exact hm

theorem net {P : Set (Space d)} (hp : DenseOrigins P) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℝ in atTop, ∃ t : Finset (Space d),
      Separated a (t : Set (Space d)) ∧ (∀ z ∈ t, ‖z‖ < R/2) ∧
      (∀ z ∈ t, z ∈ P) ∧ b * vol d R ≤ (t.card:ℝ) := by
  obtain ⟨M,hM,hP⟩ := hp
  have hv := volume_pos d (add_pos hM ha)
  refine ⟨(1/4)^d / vol d (M+a),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (4*M)] with R hR
  let Q := P ∩ ball (0:Space d) (R/2)
  have hb : Bornology.IsBounded Q := isBounded_ball.subset Set.inter_subset_right
  obtain ⟨t,_,hs,ht,hcov⟩ := augment_bounded (s:=∅) ha (by simp [Separated]) hb (by simp)
  refine ⟨t,hs,fun z hz => by simpa [mem_ball] using (ht z hz).2,fun z hz => (ht z hz).1,?_⟩
  have hsub : ball (0:Space d) (1/4*R) ⊆ ⋃ z ∈ t, ball z (M+a) := by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    obtain ⟨z,hz,hxz⟩ := hP x
    have hz' : z ∈ Q := by
      refine ⟨hz,?_⟩
      rw [mem_ball,dist_zero_right]
      have hzx := dist_triangle z x 0
      rw [dist_zero_right,dist_zero_right,dist_comm z x] at hzx
      linarith
    obtain ⟨w,hw,hzw⟩ := hcov z hz'
    exact Set.mem_iUnion₂.mpr ⟨w,hw,(dist_triangle x z w).trans_lt (add_lt_add hxz hzw)⟩
  have hh := cover_vol hsub
  unfold vol at hh
  rw [Measure.addHaar_ball_mul_of_pos volume _ (by norm_num : (0:ℝ)<1/4),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    show Module.finrank ℝ (Space d) = d by simp [Space]] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hv]
  exact hh


#print axioms all_dense
#print axioms lattice_dense
#print axioms cover_vol
#print axioms net
end Sharpness.Packing.Rigidity
