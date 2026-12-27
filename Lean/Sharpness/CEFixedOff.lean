import Sharpness.CEBadPairs

/-! Failure of the finite criterion has a local consequence independent of
the ambient observation radius. The same length and the same tolerance work
for every sufficiently large dense finite configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter MeasureTheory
open scoped SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

def ShortOff (B ε : ℝ) (x y : Space d) := dist x y < B ∧ Off ε x y

theorem short_comm (x y : Space d) {B ε : ℝ} : ShortOff B ε x y ↔ ShortOff B ε y x := by
  rw [ShortOff, ShortOff, dist_comm x y, off_comm x y]

theorem short_matching (B ε : ℝ) (s : Finset (Space d)) :
    ∃ u : Finset (Space d), u ⊆ s ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ShortOff B ε x y → x ∈ u ∨ y ∈ u) ∧
      ∃ τ : Space d → Space d,
        ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ ShortOff B ε x (τ x) := by
  classical
  let good (u : Finset (Space d)) := ∃ τ : Space d → Space d,
    ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ ShortOff B ε x (τ x)
  let a := s.powerset.filter good
  have ha : a.Nonempty := by
    exact ⟨∅,Finset.mem_filter.mpr ⟨by simp, id, by simp⟩⟩
  obtain ⟨u,hu,hu'⟩ := Finset.exists_max_image a Finset.card ha
  obtain ⟨hsub,hg⟩ := Finset.mem_filter.mp hu
  have hus := Finset.mem_powerset.mp hsub
  refine ⟨u,hus,?_,hg⟩
  intro x hx y hy hne hlt
  by_contra! h
  obtain ⟨hxu,hyu⟩ := h
  obtain ⟨τ,hτ⟩ := hg
  let v := insert x (insert y u)
  let σ (z : Space d) := if z = x then y else if z = y then x else τ z
  have hv : good v := by
    refine ⟨σ,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp [σ,v,hne,hne.symm,hlt]
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp [σ,v,hne,hne.symm,short_comm z x,hlt]
    obtain ⟨hm,hi,hn,hd⟩ := hτ z hz
    have hh : ∀ w ∈ u, σ w = τ w := by
      intro w hw
      have hwx : w ≠ x := fun e => hxu (e ▸ hw)
      have hwy : w ≠ y := fun e => hyu (e ▸ hw)
      simp [σ,hwx,hwy]
    rw [hh z hz, hh _ hm]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),hi,hn,hd⟩
  have hvs : v ⊆ s := Finset.insert_subset hx (Finset.insert_subset hy hus)
  have hmax := hu' v (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hvs,hv⟩)
  have hxv : x ∉ insert y u := by simp [hne,hxu]
  simp [v,Finset.card_insert_of_notMem hxv,Finset.card_insert_of_notMem hyu] at hmax


theorem fixed_local_bound (hr : 0 < r) (h : ¬ Patches d r) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ R : ℝ in atTop,
      ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ ball 0 R) →
      Separated r (s : Set (Space d)) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ ShortOff B ε x y) →
      (s.card:ℝ) ≤ 3/4 * vol d R := by
  classical
  have hg : 1 / Real.sqrt 2 < 35/48 := by
    have ht : (48:ℝ)/35 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by linarith)
  obtain ⟨L,⟨h₁,h₂⟩,hL⟩ := (((no_large_clean_set h).and
    (volume_padding d (r+r+2*(d:ℝ)*r) (by positivity) (by positivity) hg)).and
    (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨ε,hε,hcap⟩ := h₁
  have hv : 0 < vol d L :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) hL).ne' measure_ball_lt_top.ne
  have hsmall : cap d r L < 35/48 * vol d L := by simpa only [cap,add_assoc] using h₂
  refine ⟨2*L, ε, by positivity, hε, ?_⟩
  filter_upwards [volume_padding d L hL (by norm_num : (0:ℝ) < 35/48)
    (by norm_num : (35:ℝ)/48 < 3/4)] with R hp
  intro s hb hs hc
  by_contra! hn
  have ht : 35/48 * vol d L * vol d (R+L) < (s.card:ℝ) * vol d L := by
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (hp.trans hn) hv
  obtain ⟨z,t,hsub,hz,hcard⟩ := local_average_any hb ht
  let e : Space d ↪ Space d := ⟨fun x => x - z,fun _ _ h => sub_left_inj.mp h⟩
  have hh : ((t.map e).card:ℝ) ≤ cap d r L := by
    apply hcap
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      change a - z ∈ closedBall 0 L
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (mem_ball.mp (hz a ha)).le
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      change r ≤ dist (a-z) (b-z)
      rw [dist_sub_right]
      exact hs (hsub ha) (hsub hb) (fun h => hxy (congrArg e h))
    · intro x hx y hy hxy ho
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      apply hc _ (hsub ha) _ (hsub hb) (fun h => hxy (congrArg e h))
      refine ⟨?_,?_⟩
      · linarith [mem_ball.mp (hz a ha),mem_ball.mp (hz b hb),dist_triangle_right a b z]
      · change Off ε (a-z) (b-z) at ho
        simpa only [Off,dist_sub_right] using ho
  rw [Finset.card_map] at hh
  exact hcard.not_ge (hh.trans hsmall.le)

def LargeMatching (B ε : ℝ) (s : Finset (Space d)) : Prop :=
  ∃ u : Finset (Space d), u ⊆ s ∧ (s.card:ℝ)/5 < u.card ∧ ∃ τ : Space d → Space d,
    ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ ShortOff B ε x (τ x)

theorem uniform_obstruction (hr : 0 < r) (h : ¬ Patches d r) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ R : ℝ in atTop,
      ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ ball 0 R) →
      Separated r (s : Set (Space d)) →
      15/16 * vol d R < s.card → LargeMatching B ε s := by
  classical
  obtain ⟨B,ε,hB,hε,hfix⟩ := fixed_local_bound hr h
  refine ⟨B,ε,hB,hε,?_⟩
  filter_upwards [hfix] with R H
  intro s hb hs hn
  obtain ⟨u,hu,hc,ht⟩ := short_matching B ε s
  have hsub := Finset.sdiff_subset (s := s) (t := u)
  have hle := H (s \ u) (fun _ hx => hb _ (hsub hx))
    (fun _ hx _ hy hn => hs (hsub hx) (hsub hy) hn) (by
      intro x hx y hy hn he
      exact (hc _ (hsub hx) _ (hsub hy) hn he).elim (Finset.mem_sdiff.mp hx).2
        (Finset.mem_sdiff.mp hy).2)
  rw [Finset.card_sdiff_of_subset hu,Nat.cast_sub (Finset.card_le_card hu)] at hle
  exact ⟨u,hu,by linarith,ht⟩

#print axioms short_matching
#print axioms fixed_local_bound
#print axioms uniform_obstruction
end Sharpness.Packing
