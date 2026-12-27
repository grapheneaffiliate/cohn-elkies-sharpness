import FitData

/-! Volume bounds for counts with separation or covering. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

theorem ball_vol (c : Space d) (hR : 0 < R) :
    volume.real (ball c R) = R^d * vol d 1 := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hR,
    show Module.finrank ℝ (Space d) = d by simp [Space],ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem separated_count {r : ℝ} (hr : 0 < r) (hs : Separated r (s : Set (Space d)))
    (hc : ∀ x ∈ s, dist x c ≤ R) (hR : 0 < R) :
    (s.card : ℝ) * (r/2)^d ≤ (R+r/2)^d := by
  let B := fun y : Space d => ball y (r/2)
  have hd : Set.PairwiseDisjoint (s : Set (Space d)) B := by
    intro y hy z hz hne
    exact ball_disjoint_ball (by rw [add_halves];exact hs hy hz hne)
  have hu : (⋃ y ∈ s, B y) ⊆ ball c (R+r/2) := by
    intro z hz
    obtain ⟨y,hy,hyz⟩ := Set.mem_iUnion₂.mp hz
    exact mem_ball.mpr (by linarith only [mem_ball.mp hyz,hc y hy,dist_triangle z y c])
  have hv := measureReal_mono (μ:=volume) hu measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),ball_vol c (by positivity)] at hv
  simp only [B,fun y => ball_vol (d:=d) y (half_pos hr),sum_const,nsmul_eq_mul] at hv
  rw [← mul_assoc] at hv
  exact le_of_mul_le_mul_right hv (vpos d)

theorem degree_le (g : Good P s c R) (x : Space d) :
    ((contacts P.r s x).card : ℝ) ≤ (3:ℝ)^d := by
  have h := Boundary.cap P.hr (contacts P.r s x)
    (fun _ hx _ hy => g.sep (mem_contacts.mp hx).1 (mem_contacts.mp hy).1)
    x 1 (fun y hy => by rw [dist_comm,(mem_contacts.mp hy).2];simp)
  norm_num at h
  exact h

theorem covering_count {ι : Type*} {I : Finset ι} (hL : 0 < L) (hR : 0 < R)
    (a : ι → Space d) (h : ∀ z ∈ ball c R, ∃ i ∈ I, dist z (a i) < L) :
    R^d ≤ (I.card : ℝ) * L^d := by
  have hs : ball c R ⊆ ⋃ i ∈ I, ball (a i) L :=
    by
      intro z hz
      obtain ⟨i,hi,hzi⟩ := h z hz
      exact Set.mem_iUnion₂.mpr ⟨i,hi,hzi⟩
  have hu := measureReal_biUnion_finset_le (μ:=volume) I (fun i => ball (a i) L)
  have hb : volume (⋃ i ∈ I, ball (a i) L) ≠ ⊤ :=
    ne_of_lt ((measure_biUnion_finset_le I (fun i => ball (a i) L)).trans_lt
      (ENNReal.sum_lt_top.mpr (fun _ _ => measure_ball_lt_top)))
  have hv := (measureReal_mono hs hb).trans hu
  simp only [fun x => ball_vol (d:=d) x hL,ball_vol c hR,sum_const,nsmul_eq_mul] at hv
  rw [← mul_assoc] at hv
  exact le_of_mul_le_mul_right hv (vpos d)

#print axioms covering_count
#print axioms separated_count
#print axioms degree_le
end Sharpness.Packing.Rigid
