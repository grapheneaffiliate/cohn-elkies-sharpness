import Sharpness.CEUnit

/-! Disjoint translates and the density of pairs near a specified displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Filter
open scoped SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {S : Set (Space d)}

theorem two_copies (hd : 0 < d) (hr : 0 < r) (hs : Separated r S) (v : Space d)
    (h : ∀ x ∈ S, ∀ y ∈ S, r ≤ dist (x + v) y)
    {f : 𝓢(Space d, ℂ)} (hf : Feasible f r) :
    upper S ≤ ENNReal.ofReal (cost f / 2) := by
  classical
  apply window_limit d (‖v‖ + r) (by positivity) S _ (half_pos (cost_pos hf))
  intro ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 (window_estimate hd hf (positive_energy hf) ε hε)
  filter_upwards [eventually_ge_atTop M] with R hR
  intro s hin
  let t := s.image (fun x => x + v)
  have dis : Disjoint t s := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have := h z (hin hz).1 _ (hin hy).1
    rw [dist_self] at this
    exact hr.not_ge this
  have sep : Separated r ((↑(t ∪ s)) : Set (Space d)) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x,hxa,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hya,rfl⟩ := Finset.mem_image.mp hy
      rw [dist_add_right]
      exact hs (hin hxa).1 (hin hya).1 (fun he => hne (by rw [he]))
    · obtain ⟨x,hxa,rfl⟩ := Finset.mem_image.mp hx
      exact h _ (hin hxa).1 _ (hin hy).1
    · obtain ⟨y,hya,rfl⟩ := Finset.mem_image.mp hy
      rw [dist_comm]
      exact h _ (hin hya).1 _ (hin hx).1
    · exact hs (hin hx).1 (hin hy).1 hne
  have hb : ∀ x ∈ t ∪ s, x ∈ ball (0 : Space d) (R+‖v‖) := by
    intro x hx
    rw [mem_ball,dist_zero_right]
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact (norm_add_le _ _).trans_lt (add_lt_add_left
        (by simpa [mem_ball] using (hin hz).2) _)
    · exact lt_of_lt_of_le (by simpa [mem_ball] using (hin hx).2 : ‖x‖ < R)
        (le_add_of_nonneg_right (norm_nonneg _))
  have hc : t.card = s.card := Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)
  have he := (le_add_of_nonneg_right (off_diagonal hf sep)).trans
    (hM (R+‖v‖) (hR.trans (le_add_of_nonneg_right (norm_nonneg _))) _ hb)
  rw [Finset.card_union_of_disjoint dis, hc, Nat.cast_add, add_assoc R, mul_comm (f 0).re] at he
  have he' := (mul_le_mul_iff_left₀ hf.first_pos).mp he
  unfold vol at he'
  linarith only [he']

theorem half_bound (hd : 0 < d) (hr : 0 < r) (hs : Separated r S) (v : Space d)
    (h : ∀ x ∈ S, ∀ y ∈ S, r ≤ dist (x + v) y) :
    upper S ≤ ENNReal.ofReal (LP d r / 2) := by
  obtain ⟨f,hf,_⟩ := near_test d hr one_pos
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (two_copies hd hr hs v h hf)
  rw [← ENNReal.ofReal_toReal fin]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply le_csInf (Ratios_nonempty _ hr)
  rintro t ⟨g,hg,rfl⟩
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (two_copies hd hr hs v h hg)
  rw [ENNReal.toReal_ofReal (half_pos (cost_pos hg)).le] at hu
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hu

def displaced (v : Space d) (r : ℝ) (S : Set (Space d)) : Set (Space d) :=
  {x ∈ S | ∃ y ∈ S, dist (x+v) y < r}

theorem displaced_lower (hd : 0 < d) (hr : 0 < r) (hs : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r)) (v : Space d) :
    ENNReal.ofReal (LP d r / 2) ≤ upper (displaced v r S) := by
  let C := displaced v r S
  have hsep : Separated r (S \ C) := fun _ hx _ hy ne => hs hx.1 hy.1 ne
  have h := half_bound hd hr hsep v (fun x hx y hy => le_of_not_gt fun he =>
    hx.2 ⟨hx.1, y, hy.1, he⟩)
  have hsub : S ⊆ C ∪ (S \ C) := by
    intro x hx
    by_cases hc : x ∈ C
    · exact Or.inl hc
    · exact Or.inr ⟨hx,hc⟩
  have hle := ((upper_mono hsub).trans (upper_union_le _ _)).trans (add_le_add le_rfl h)
  rw [he, ← add_halves (LP d r), ENNReal.ofReal_add (half_pos (lp_pos d hr)).le
    (half_pos (lp_pos d hr)).le] at hle
  rw [add_halves] at hle
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp (by rwa [add_comm (upper C)] at hle)

theorem differences_cover (hd : 0 < d) (hr : 0 < r) (hs : Separated r S)
    (he : ENNReal.ofReal (LP d r / 2) < upper S) (v : Space d) :
    ∃ x ∈ S, ∃ y ∈ S, dist v (x-y) < r := by
  by_contra! h
  have h' := half_bound hd hr hs v (fun x hx y hy => by
    simpa [dist_eq_norm, sub_sub_eq_add_sub, add_comm] using h y hy x hx)
  exact he.not_ge h'

#print axioms displaced_lower
#print axioms differences_cover
#print axioms two_copies
#print axioms half_bound

end Sharpness.Packing
