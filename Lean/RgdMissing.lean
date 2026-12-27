import RgdEven
import RgdGap

/-! A missing affine combination can be inserted without disturbing the packing. Disjoint occurrences can be filled simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def completion (S : Set (Space d)) : Set (Space d) := {x | ∃ y ∈ S, x-y ∈ hullZ S}

theorem mem_completion (hx : x ∈ S) : x ∈ completion S :=
  ⟨x,hx,sub_mem_hullZ hx hx⟩

theorem completion_separated (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hs : Thick r S) : Separated r (completion S) := by
  obtain ⟨_,_,_,_,_,h⟩ := grid_structure hd hr hs.1 hs.2.2 hl hs.2.1
  rintro x ⟨a,ha,hxa⟩ y ⟨b,hb,hyb⟩ hxy
  rw [dist_eq_norm]
  apply h _ _ (sub_ne_zero.mpr hxy)
  convert (hullZ S).sub_mem ((hullZ S).add_mem hxa (sub_mem_hullZ ha hb)) hyb using 1
  abel

theorem missing_witness (h : Missing T (viewed u S)) :
    ∃ p ∈ completion S, p ∉ S ∧ ‖p-u‖ < 3*T := by
  obtain ⟨x,hx,y,hy,z,hz,hx',hy',hz',hn⟩ := h
  refine ⟨x-y+z+u,⟨z+u,hz,?_⟩,hn,?_⟩
  · rw [add_sub_add_right_eq_sub,add_sub_cancel_right]
    rw [← add_sub_add_right_eq_sub x y u]
    exact sub_mem_hullZ (mem_viewed.mp hx) (mem_viewed.mp hy)
  · rw [add_sub_cancel_right]
    exact triple_norm hx' hy' hz'

theorem missing_charge (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hT : 0 < T) : Charged (Thick (d:=d) r) (Missing T) := by
  classical
  refine ⟨2*(3*T),1,by positivity,one_pos,fun ε hε => ?_⟩
  filter_upwards [uniform hd hr (show LP d r < 1+ε by linarith),
    eventually_gt_atTop (6*T)] with R hu hR
  intro X hX t ht hb hm
  obtain ⟨s,he,hn⟩ := count_finite hr hX.1 R
  choose! p hp using fun z hz => missing_witness (hm z hz)
  have hi := separate_witness (p := p) ht (fun z hz => (hp z hz).2.2)
  have ha : Disjoint s (t.image p) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (hp z hz).2.1 (he.subset hx).1
  have hs : (↑(s ∪ t.image p) : Set (Space d)) ⊆ completion X ∩ ball 0 R := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact ⟨mem_completion (he.subset h).1,(he.subset h).2⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    refine ⟨(hp z hz).1,?_⟩
    rw [mem_ball,dist_zero_right]
    have h := norm_sub_le (p z-z) (-z)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
    linarith [hb z hz,(hp z hz).2.2]
  have hsep := completion_separated hd hr hl hX
  have h := (count_lower hr hsep hs).trans (hu _ hsep)
  rwa [card_union_of_disjoint ha,card_image_of_injOn hi,Nat.cast_add,hn,← one_mul (t.card:ℝ)] at h


#print axioms mem_completion
#print axioms completion_separated
#print axioms missing_witness
#print axioms missing_charge
end Sharpness.Packing.Rigidity
