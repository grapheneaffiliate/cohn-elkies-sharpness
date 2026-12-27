import Sharpness.ProofBoundary

/-! If the geometric implication fails, disagreement with even squared
distances must persist on many disjoint pairs of the same dense window.
The accuracy is fixed before the configuration is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {r : ℝ}

def Off (ε : ℝ) (x y : Space d) := ∀ m : ℕ, ε < |dist x y ^ 2 - 2*m|

theorem off_comm (x y : Space d) {ε : ℝ} : Off ε x y ↔ Off ε y x := by
  simp only [Off,dist_comm x y]

theorem off_matching (ε : ℝ) (s : Finset (Space d)) :
    ∃ u : Finset (Space d), u ⊆ s ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Off ε x y → x ∈ u ∨ y ∈ u) ∧
      ∃ τ : Space d → Space d,
        ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ Off ε x (τ x) := by
  classical
  let good (u : Finset (Space d)) := ∃ τ : Space d → Space d,
    ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ Off ε x (τ x)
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
    · simp [σ,v,hne,hne.symm,off_comm z x,hlt]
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

def cap (d : ℕ) (r R : ℝ) := 1 / Real.sqrt 2 * vol d (R+r+r+2*(d:ℝ)*r)

theorem no_large_clean_set (h : ¬ Patches d r) :
    ∀ᶠ R : ℝ in atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ t : Finset (Space d),
      (∀ x ∈ t, x ∈ closedBall 0 R) → Separated r (t : Set (Space d)) →
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ Off ε x y) → (t.card:ℝ) ≤ cap d r R := by
  unfold Patches at h
  push Not at h
  obtain ⟨T,hT⟩ := h
  filter_upwards [eventually_gt_atTop T] with R hr
  let n := ⌊cap d r R⌋₊+1
  have hn : cap d r R < n := by simpa [n] using Nat.lt_floor_add_one (cap d r R)
  have hno := hT R hr n hn
  unfold ApproxPatch at hno
  push Not at hno
  obtain ⟨ε,hε,hbad⟩ := hno
  refine ⟨ε,hε,?_⟩
  intro t hb hs hg
  by_contra! ht
  have hc : 0 ≤ cap d r R := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hle : n ≤ t.card := (Nat.floor_lt hc).mpr ht
  let p := fun i : Fin n => t.equivFin.symm (Fin.castLE hle i)
  obtain ⟨i,j,hij,he⟩ := hbad (fun i => (p i).val) (fun i => hb _ (p i).property)
  have hne : (p i).val ≠ (p j).val := by
    intro eq
    have hj := t.equivFin.symm.injective (Subtype.ext eq : p i = p j)
    exact hij (Fin.ext (congrArg (fun k : Fin t.card => k.val) hj))
  exact hg _ (p i).property _ (p j).property hne
    (he ((hs (p i).property (p j).property hne).trans (le_add_of_nonneg_right hε.le)))

theorem cover_budget (hr : 0 < r) (h : ¬ Patches d r) :
    ∀ᶠ R : ℝ in atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ s : Finset (Space d),
      (∀ x ∈ s, x ∈ closedBall 0 R) → Separated r (s : Set (Space d)) →
      ∀ u : Finset (Space d), u ⊆ s →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Off ε x y → x ∈ u ∨ y ∈ u) →
      (s.card:ℝ) - u.card < 3/4 * vol d R := by
  classical
  have hg : 1 / Real.sqrt 2 < 3/4 := by
    have ht : (4:ℝ)/3 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by linarith)
  filter_upwards [no_large_clean_set h,
    volume_padding d (r+r+2*(d:ℝ)*r) (by positivity) (by positivity) hg] with R hn hp
  obtain ⟨ε,hε,ht⟩ := hn
  refine ⟨ε,hε,?_⟩
  intro s hb hs u hu hc
  have hsub := Finset.sdiff_subset (s := s) (t := u)
  have hle := ht (s \ u) (fun _ hx => hb _ (hsub hx))
    (fun _ hx _ hy hn => hs (hsub hx) (hsub hy) hn) (by
      intro x hx y hy hn he
      exact (hc _ (hsub hx) _ (hsub hy) hn he).elim (Finset.mem_sdiff.mp hx).2
        (Finset.mem_sdiff.mp hy).2)
  rw [Finset.card_sdiff_of_subset hu,Nat.cast_sub (Finset.card_le_card hu)] at hle
  exact hle.trans_lt (by simpa only [cap,add_assoc] using hp)

/-- Each covered vertex belongs to a disjoint pair by the involution τ. -/
def ManyOff (r R ε : ℝ) (s : Finset (Space d)) : Prop :=
  (∀ x ∈ s, x ∈ closedBall 0 R) ∧ 15/16 * vol d R < s.card ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
  ∃ u : Finset (Space d), u ⊆ s ∧ (s.card:ℝ)/5 < u.card ∧ ∃ τ : Space d → Space d,
    ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ Off ε x (τ x)

theorem persistent_matching (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (h : ¬ Patches d r) :
    ∀ᶠ R : ℝ in atTop, ∃ ε : ℝ, 0 < ε ∧ ∃ s : Finset (Space d), ManyOff r R ε s := by
  filter_upwards [cover_budget hr h,eventually_gt_atTop (0:ℝ)] with R H hR
  obtain ⟨ε,hε,hbudget⟩ := H
  obtain ⟨s,hn,hb,hp⟩ := persistent_finset (by norm_num : (0:ℝ)<15/16)
    (by norm_num) hd hr hl he hR
  obtain ⟨u,hu,hc,ht⟩ := off_matching ε s
  have hs : Separated r (s : Set (Space d)) := fun _ hx _ hy h => (hp _ hx _ hy h).1
  have hle := hbudget s hb hs u hu hc
  exact ⟨ε,hε,s,hb,hn,hp,u,hu,by linarith,ht⟩

theorem leech_no_off {ε : ℝ} (he : 0 < ε) (x y : Space 24)
    (hx : x ∈ Leech.normalized Leech.Golay.C) (hy : y ∈ Leech.normalized Leech.Golay.C) :
    ¬ Off ε x y := by
  obtain ⟨m,hm⟩ := Leech.normalized_even Leech.Golay.code
    ((Leech.normalized Leech.Golay.C).sub_mem hx hy)
  intro h
  have hh := h m
  rw [dist_eq_norm,hm,sub_self,abs_zero] at hh
  exact he.not_ge hh.le

#print axioms off_matching
#print axioms no_large_clean_set
#print axioms cover_budget
#print axioms persistent_matching
#print axioms leech_no_off
end Sharpness.Packing
