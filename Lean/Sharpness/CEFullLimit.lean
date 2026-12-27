import Sharpness.CEQuiet

/-! Compactness for bounded, separated patches with simultaneous lower bounds
for every translate of a continuous function. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter Finset
open scoped Topology
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {r R N : ℝ} {f : Space d → ℂ}

theorem full_limit (hr : 0 < r) (hf : Continuous f)
    (hp : ∀ δ : ℝ, 0 < δ → ∃ s : Finset (Space d),
      (∀ x ∈ s, x ∈ ball 0 R) ∧ N < s.card ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      ∀ z ∈ ball (0 : Space d) (R-r), 1-δ ≤ ∑ x ∈ s, (f (z-x)).re) :
    ∃ s : Finset (Space d), (∀ x ∈ s, x ∈ closedBall 0 R) ∧ N < s.card ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      ∀ z ∈ ball (0 : Space d) (R-r), 1 ≤ ∑ x ∈ s, (f (z-x)).re := by
  classical
  let δ (n : ℕ) := 1 / ((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hb hn hs hl using fun n => hp (δ n) (by unfold δ; positivity)
  obtain ⟨K,_,hcap⟩ := window_cap (d := d) hr R
  obtain ⟨M,hM⟩ := exists_nat_gt K
  have hfin : ∃ᶠ n in atTop, ∃ k ∈ range M, (s n).card = k := by
    refine Frequently.of_forall fun n => ⟨(s n).card,mem_range.mpr ?_,rfl⟩
    have hle := hcap 0 (s n) (fun _ hx _ hy hne => (hs n _ hx _ hy hne).1) (hb n)
    exact_mod_cast hle.trans_lt hM
  obtain ⟨k,_,hk⟩ := (frequently_exists_finset _).mp hfin
  obtain ⟨φ,hφ,hkφ⟩ := extraction_of_frequently_atTop hk
  let e (n : ℕ) : Fin k ≃ s (φ n) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hkφ n])).symm
  let p (n : ℕ) (i : Fin k) : Space d := (e n i).val
  have hmem (n i) : p n i ∈ s (φ n) := (e n i).property
  have hinj (n) : Function.Injective (p n) :=
    fun _ _ h => (e n).injective (Subtype.ext h)
  have hp' (n i j) (h : i ≠ j) : r ≤ dist (p n i) (p n j) ∧
      Persistent r (p n i - p n j) :=
    hs _ _ (hmem n i) _ (hmem n j) ((hinj n).ne h)
  have hw (n) : p n ∈ Windows d k r R :=
    ⟨fun i => ball_subset_closedBall (hb _ _ (hmem n i)),fun i j h => (hp' n i j h).1⟩
  obtain ⟨q,hq,ψ,hψ,ht⟩ := (compact_windows d k r R).tendsto_subseq (x := p) hw
  have hqi : Function.Injective q := by
    intro i j he
    by_contra hne
    have h := hq.2 i j hne
    rw [he,dist_self] at h
    exact hr.not_ge h
  refine ⟨univ.image q,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hq.1 i
  · rw [card_image_of_injective _ hqi,card_univ,Fintype.card_fin,← hkφ 0]
    exact hn _
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have hij : i ≠ j := fun h => hne (congrArg q h)
    refine ⟨hq.2 i j hij,?_⟩
    intro U ho hu
    have hsub := (tendsto_pi_nhds.mp ht i).sub (tendsto_pi_nhds.mp ht j)
    obtain ⟨n,hU⟩ := (hsub.eventually (ho.eventually_mem hu)).exists
    exact (hp' (ψ n) i j hij).2 U ho hU
  intro z hz
  rw [sum_image hqi.injOn]
  let F (w : Fin k → Space d) := ∑ i, (f (z-w i)).re
  have hc : Continuous F := by unfold F; fun_prop
  have he : Tendsto (fun n => F (p (ψ n)) + δ (φ (ψ n))) atTop (𝓝 (F q)) := by
    have h := (hc.continuousAt.tendsto.comp ht).add
      ((hδ.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)
    simpa only [add_zero,Function.comp_def] using h
  refine ge_of_tendsto he (.of_forall fun n => ?_)
  have him (m : ℕ) : univ.image (p m) = s (φ m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hmem m i
    intro hx
    exact mem_image.mpr ⟨(e m).symm ⟨x,hx⟩,mem_univ _,by simp [p]⟩
  have h := hl (φ (ψ n)) z hz
  rw [← him (ψ n),sum_image (hinj _).injOn] at h
  exact sub_le_iff_le_add.mp h

#print axioms full_limit
end Sharpness.Packing
