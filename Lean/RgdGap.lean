import RgdStationary

/-! A failure of closure under the affine difference operation is visible in a bounded neighborhood. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def Missing (T : ℝ) (S : Set (Space d)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ‖x‖ < T ∧ ‖y‖ < T ∧ ‖z‖ < T ∧ x-y+z ∉ S

def ClosedTriples (S : Set (Space d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x-y+z ∈ S

theorem triple_norm (hx : ‖x‖ < T) (hy : ‖y‖ < T) (hz : ‖z‖ < T) :
    ‖x-y+z‖ < 3*T := by
  linarith [norm_add_le (x-y) z,norm_sub_le x y]

theorem bound_partner (hx : ε ≤ T-‖x‖) (hu : dist x u < ε) : ‖u‖ < T := by
  have h := dist_triangle u x 0
  rw [dist_zero_right,dist_zero_right,dist_comm u x] at h
  linarith

theorem missing_open (hr : 0 < r) (hT : 0 < T) : LocalOpen r (Missing (d:=d) T) := by
  rintro S hs ⟨x,hx,y,hy,z,hz,hx',hy',hz',hn⟩
  have hcl : IsClosed S := Metric.isClosed_of_pairwise_le_dist hr hs
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl (x-y+z) hn
  let ε := min (δ/5) (min (T-‖x‖) (min (T-‖y‖) (T-‖z‖)))
  have hε : 0 < ε := by
    simp only [ε,lt_min_iff]
    exact ⟨by positivity,sub_pos.mpr hx',sub_pos.mpr hy',sub_pos.mpr hz'⟩
  have hm : ε ≤ δ/5 ∧ ε ≤ T-‖x‖ ∧ ε ≤ T-‖y‖ ∧ ε ≤ T-‖z‖ := by
    simp only [← le_min_iff]
    exact le_rfl
  refine ⟨3*T,ε,by positivity,hε,?_⟩
  intro X _ ho
  obtain ⟨u,hu,hu'⟩ := ho.1 x hx (by linarith)
  obtain ⟨v,hv,hv'⟩ := ho.1 y hy (by linarith)
  obtain ⟨w,hw,hw'⟩ := ho.1 z hz (by linarith)
  have h1 := bound_partner hm.2.1 hu'
  have h2 := bound_partner hm.2.2.1 hv'
  have h3 := bound_partner hm.2.2.2 hw'
  refine ⟨u,hu,v,hv,w,hw,h1,h2,h3,?_⟩
  intro ht
  obtain ⟨p,hp,ht'⟩ := ho.2 _ ht (triple_norm h1 h2 h3)
  apply hb _ hp
  rw [mem_ball,dist_comm]
  linarith [hm.1,dist_sub_sub_le x y u v,dist_add_add_le (x-y) z (u-v) w,
    dist_triangle (x-y+z) (u-v+w) p]

theorem no_missing (h : ∀ n : ℕ, ¬Missing (n+1) S) : ClosedTriples S := by
  intro x hx y hy z hz
  obtain ⟨n,hn⟩ := exists_nat_gt (max ‖x‖ (max ‖y‖ ‖z‖))
  simp only [max_lt_iff] at hn
  by_contra he
  exact h n ⟨x,hx,y,hy,z,hz,by linarith,by linarith,by linarith,he⟩


#print axioms triple_norm
#print axioms bound_partner
#print axioms missing_open
#print axioms no_missing
end Sharpness.Packing.Rigidity
