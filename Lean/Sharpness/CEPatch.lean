import Sharpness.CEGridEight

/-! Compactness for a fixed approximate finite configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Filter Metric
open scoped Topology
noncomputable section
namespace Sharpness.Packing

def ApproxPatch (d n : ℕ) (r R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : Fin n → Space d,
    (∀ i, p i ∈ closedBall 0 R) ∧
    ∀ i j, i ≠ j → r ≤ dist (p i) (p j) + ε ∧
      ∃ m : ℕ, |dist (p i) (p j)^2 - 2*m| ≤ ε

variable {d n : ℕ} {r R : ℝ}

theorem closed_even {x : ℕ → ℝ} {a : ℝ} {e : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ i, ∃ m : ℕ, |x i - 2*m| ≤ e i) :
    ∃ m : ℕ, a = 2*m := by
  choose m h using hm
  have hl : Tendsto (fun i => (x i - e i)/2) atTop (𝓝 (a/2)) := by
    simpa using (hx.sub he).div_const 2
  have hu : Tendsto (fun i => (x i + e i)/2) atTop (𝓝 (a/2)) := by
    simpa using (hx.add he).div_const 2
  have hc : Tendsto (fun i => (m i:ℝ)) atTop (𝓝 (a/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · intro i
      dsimp
      linarith [(abs_le.mp (h i)).2]
    · intro i
      dsimp
      linarith [(abs_le.mp (h i)).1]
  obtain ⟨k,hk⟩ := Nat.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hc
    (Eventually.of_forall (fun i => ⟨m i,rfl⟩))
  exact ⟨k,by linarith⟩

theorem close_patch (hr : 0 < r) (h : ApproxPatch d n r R) :
    ∃ s : Finset (Space d), s.card = n ∧ (∀ x ∈ s, x ∈ ball (0 : Space d) (R+r)) ∧
      Separated r (s : Set (Space d)) ∧ SquaredGrid 2 (s : Set (Space d)) := by
  classical
  let e := fun k : ℕ => (1:ℝ)/(k+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hb hp using fun k => h (e k) (by unfold e; positivity)
  have hc : IsCompact {p : Fin n → Space d | ∀ i, p i ∈ closedBall 0 R} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  obtain ⟨q,hq,φ,hφ,ht⟩ := hc.tendsto_subseq hb
  have hh := he.comp hφ.tendsto_atTop
  have ha (i j : Fin n) (hne : i ≠ j) :
      r ≤ dist (q i) (q j) ∧ ∃ m : ℕ, dist (q i) (q j)^2 = 2*m := by
    have hf := (tendsto_pi_nhds.mp ht i).dist (tendsto_pi_nhds.mp ht j)
    refine ⟨?_,closed_even (hf.pow 2) hh (fun k => (hp (φ k) i j hne).2)⟩
    have hle := ge_of_tendsto' (hf.add hh) (fun k => (hp (φ k) i j hne).1)
    simpa using hle
  have hi : Function.Injective q := by
    intro i j heq
    by_contra hn
    have hl := (ha i j hn).1
    rw [heq,dist_self] at hl
    exact hr.not_ge hl
  let s := Finset.univ.image q
  have rep (x : Space d) (hx : x ∈ s) : ∃ i, q i = x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  refine ⟨s,by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin],
    ?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := rep x hx
    exact closedBall_subset_ball (lt_add_of_pos_right _ hr) (hq i)
  · intro x hx y hy hn
    obtain ⟨i,rfl⟩ := rep x hx
    obtain ⟨j,rfl⟩ := rep y hy
    exact (ha i j (fun h => hn (congrArg q h))).1
  · intro x hx y hy hn
    obtain ⟨i,rfl⟩ := rep x hx
    obtain ⟨j,rfl⟩ := rep y hy
    exact (ha i j (fun h => hn (congrArg q h))).2

#print axioms closed_even
#print axioms close_patch

end Sharpness.Packing
