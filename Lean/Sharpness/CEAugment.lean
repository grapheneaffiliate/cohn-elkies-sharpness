import Sharpness.CEPhase

/-! A separated patch in a bounded region extends to a finite saturated patch. -/

set_option autoImplicit false
namespace Sharpness.Packing
open Metric

theorem augment_bounded {d : ℕ} {r : ℝ} (hr : 0 < r)
    {s : Finset (Space d)} (hs : Separated r (s : Set (Space d)))
    {B : Set (Space d)} (hB : Bornology.IsBounded B) (hb : ∀ x ∈ s, x ∈ B) :
    ∃ u : Finset (Space d), s ⊆ u ∧ Separated r (u : Set (Space d)) ∧
      (∀ x ∈ u, x ∈ B) ∧ ∀ z ∈ B, ∃ x ∈ u, dist z x < r := by
  classical
  have hex : ∃ M : Set (Space d), (s : Set (Space d)) ⊆ M ∧
      Maximal (fun t => t ⊆ B ∧ Separated r t) M := by
    refine zorn_subset_nonempty {t | t ⊆ B ∧ Separated r t}
      (fun c hc hd _ => ?_) _ ⟨fun x hx => hb x hx,hs⟩
    refine ⟨⋃₀ c,⟨Set.sUnion_subset fun _ ht => (hc ht).1,?_⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
    exact (Set.pairwise_sUnion hd.directedOn).mpr fun _ ht => (hc ht).2
  obtain ⟨M,hsub,hmax⟩ := hex
  obtain ⟨hMB,hM⟩ := hmax.prop
  have hf : M.Finite := by
    simpa only [Set.inter_eq_self_of_subset_left hMB] using separated_locally_finite hr hM hB
  refine ⟨hf.toFinset,fun x hx => hf.mem_toFinset.mpr (hsub hx),
    by simpa only [hf.coe_toFinset] using hM,fun _ hx => hMB (hf.mem_toFinset.mp hx),?_⟩
  intro z hz
  by_contra! h
  have hfar (x : Space d) (hx : x ∈ M) : r ≤ dist z x := h x (hf.mem_toFinset.mpr hx)
  have hsep : Separated r (insert z M) := by
    intro x hx y hy hne
    rcases Set.mem_insert_iff.mp hx with rfl | hmx <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hmy
    · exact (hne rfl).elim
    · exact hfar _ hmy
    · rw [dist_comm]; exact hfar _ hmx
    · exact hM hmx hmy hne
  have hins : insert z M ⊆ B := Set.insert_subset hz hMB
  have hzM : z ∈ M :=
    hmax.2 ⟨hins,hsep⟩ (Set.subset_insert z M) (Set.mem_insert z M)
  exact hr.not_ge ((hfar z hzM).trans_eq (dist_self z))

theorem augment (d : ℕ) {r T : ℝ} (hr : 0 < r)
    {s : Finset (Space d)} (hs : Separated r (s : Set (Space d)))
    (hb : ∀ x ∈ s, x ∈ ball 0 T) :
    ∃ u : Finset (Space d), s ⊆ u ∧ Separated r (u : Set (Space d)) ∧
      (∀ x ∈ u, x ∈ ball 0 T) ∧
      ∀ z ∈ ball (0 : Space d) T, ∃ x ∈ u, dist z x < r :=
  augment_bounded hr hs isBounded_ball hb

theorem augment_witness (d : ℕ) :
    ∃ u : Finset (Space d), 0 ∈ u ∧ Separated 1 (u : Set (Space d)) ∧
      (∀ x ∈ u, x ∈ ball 0 2) ∧
      ∀ z ∈ ball (0 : Space d) 2, ∃ x ∈ u, dist z x < 1 := by
  have hs : Separated 1 (({0} : Finset (Space d)) : Set (Space d)) := by
    intro x hx y hy hne
    simp only [Finset.mem_coe,Finset.mem_singleton] at hx hy
    exact (hne (hx.trans hy.symm)).elim
  obtain ⟨u,hsub,h⟩ := augment d (T:=2) one_pos hs (by simp)
  exact ⟨u,hsub (by simp),h⟩

theorem augment_zero_failure (d : ℕ) :
    ¬ ∃ u : Finset (Space d), ∀ z ∈ ball (0 : Space d) 2, ∃ x ∈ u, dist z x < 0 := by
  rintro ⟨u,h⟩
  obtain ⟨_,_,hx⟩ := h 0 (mem_ball_self (by norm_num))
  exact dist_nonneg.not_gt hx

#print axioms augment_bounded
#print axioms augment
#print axioms augment_witness
#print axioms augment_zero_failure
end Sharpness.Packing
