import Sharpness.CEContact
import Sharpness.CEProof

/-!
# Density of centers in near contact

A set meeting every pair at distance below a threshold must account
for at least the excess over the packing bound at that threshold.
When squared distances lie on a positive grid, the next grid level
above the squared separation gives an explicit bound for exact contacts.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing

variable {d : ℕ} {r s a : ℝ} {S C T : Set (Space d)}

/-- A vertex cover estimate, independent of equality or separation of S. -/
theorem upper_cover_lower (hd : 0 < d) (hs : 0 < s)
    (hC : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y < s → x ∈ C ∨ y ∈ C) :
    upper S - ENNReal.ofReal (LP d s) ≤ upper C := by
  have hsep : Separated s (S \ C) := by
    intro x hx y hy hn
    exact le_of_not_gt fun h => (hC x hx.1 y hy.1 hn h).elim hx.2 hy.2
  have hu : upper (S \ C) ≤ density d s :=
    le_iSup_of_le _ (le_iSup_of_le hsep le_rfl)
  have hsub : S ⊆ C ∪ (S \ C) := by
    intro x hx
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  apply tsub_le_iff_right.mpr
  exact ((upper_mono hsub).trans (upper_union_le _ _)).trans
    (add_le_add le_rfl (hu.trans (cohn_elkies d hd s hs)))

/-- Centers with a distinct neighbor at distance strictly below the threshold. -/
def nearCenters (s : ℝ) (S : Set (Space d)) : Set (Space d) :=
  {x ∈ S | ∃ y ∈ S, x ≠ y ∧ dist x y < s}

theorem near_centers_density (hd : 0 < d) (hr : 0 < r)
    (he : upper S = ENNReal.ofReal (LP d r)) (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (LP d r - LP d (r+ε)) ≤ upper (nearCenters (r+ε) S) := by
  have hs := add_pos hr hε
  rw [ENNReal.ofReal_sub _ (lp_pos d hs).le, ← he]
  exact upper_cover_lower hd hs fun x hx y hy hn h => Or.inl ⟨hx,y,hy,hn,h⟩

/-- The same positive lower bound persists when excluding any bounded
region from both endpoints. -/
theorem near_centers_outside_density (hd : 0 < d) (hr : 0 < r) (hS : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r)) (ε : ℝ) (hε : 0 < ε)
    (hb : Bornology.IsBounded T) :
    0 < ENNReal.ofReal (LP d r - LP d (r+ε)) ∧
    ENNReal.ofReal (LP d r - LP d (r+ε)) ≤ upper (nearCenters (r+ε) (S \ T)) := by
  exact ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr (lp_strict_anti hd hr (lt_add_of_pos_right r hε))),
    near_centers_density hd hr ((upper_sdiff_bounded hd hr hS hb).trans he) ε hε⟩

theorem sharp_near_contact_outside (hd : 0 < d) (hr : 0 < r) (hS : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r)) (ε : ℝ) (hε : 0 < ε)
    (hb : Bornology.IsBounded T) :
    ∃ x ∈ S \ T, ∃ y ∈ S \ T, x ≠ y ∧ r ≤ dist x y ∧ dist x y < r+ε :=
  near_contact_outside hd hr (comparison d hd) hS he ε hε hb

theorem sharp_infinite_near_contacts (hd : 0 < d) (hr : 0 < r) (hS : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r)) (ε : ℝ) (hε : 0 < ε) :
    {p : Space d × Space d | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
      r ≤ dist p.1 p.2 ∧ dist p.1 p.2 < r+ε}.Infinite :=
  infinite_near_contacts hd hr (comparison d hd) hS he ε hε

/-- Squared distances between distinct centers lie in the nonnegative multiples of a. -/
def SquaredGrid (a : ℝ) (S : Set (Space d)) : Prop :=
  S.Pairwise fun x y => ∃ n : ℕ, dist x y ^ 2 = a * n

def nextGridRadius (a r : ℝ) : ℝ := Real.sqrt (a * ((⌊r^2 / a⌋₊ : ℝ) + 1))

theorem lt_next_grid_radius (r : ℝ) (ha : 0 < a) : r < nextGridRadius a r := by
  apply Real.lt_sqrt_of_sq_lt
  rw [mul_comm]
  exact (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)

theorem grid_distance_eq (hr : 0 < r) (ha : 0 < a) (hS : Separated r S)
    (hg : SquaredGrid a S) {x y : Space d} (hx : x ∈ S) (hy : y ∈ S) (hn : x ≠ y)
    (hu : dist x y < nextGridRadius a r) : dist x y = r := by
  obtain ⟨n, hn'⟩ := hg hx hy hn
  have hu' := (Real.lt_sqrt dist_nonneg).mp hu
  rw [hn', mul_lt_mul_iff_right₀ ha, ← Nat.cast_add_one] at hu'
  have hle : n ≤ ⌊r^2 / a⌋₊ := Nat.le_of_lt_succ (Nat.cast_lt.mp hu')
  have hle' : (n : ℝ) ≤ r^2 / a := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  refine le_antisymm ((sq_le_sq₀ dist_nonneg hr.le).mp ?_) (hS hx hy hn)
  rw [hn', mul_comm]
  exact (le_div_iff₀ ha).mp hle'

def contactCenters (r : ℝ) (S : Set (Space d)) : Set (Space d) :=
  {x ∈ S | ∃ y ∈ S, x ≠ y ∧ dist x y = r}

/-- Positive density of centers in exact contact on a squared grid.
No hypothesis that the separation itself belongs to the grid is needed. -/
theorem grid_contact_density (hd : 0 < d) (hr : 0 < r) (ha : 0 < a)
    (hS : Separated r S) (he : upper S = ENNReal.ofReal (LP d r)) (hg : SquaredGrid a S) :
    0 < ENNReal.ofReal (LP d r - LP d (nextGridRadius a r)) ∧
    ENNReal.ofReal (LP d r - LP d (nextGridRadius a r)) ≤ upper (contactCenters r S) := by
  have hs := lt_next_grid_radius r ha
  refine ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr (lp_strict_anti hd hr hs)), ?_⟩
  rw [ENNReal.ofReal_sub _ (lp_pos d (hr.trans hs)).le, ← he]
  exact upper_cover_lower hd (hr.trans hs) fun x hx y hy hn h =>
    Or.inl ⟨hx,y,hy,hn,grid_distance_eq hr ha hS hg hx hy hn h⟩

theorem grid_infinite_contact_centers (hd : 0 < d) (hr : 0 < r) (ha : 0 < a)
    (hS : Separated r S) (he : upper S = ENNReal.ofReal (LP d r)) (hg : SquaredGrid a S) :
    (contactCenters r S).Infinite := by
  obtain ⟨hp,hl⟩ := grid_contact_density hd hr ha hS he hg
  intro hf
  exact (hp.trans_le hl).ne' (upper_finite hd hf)

theorem grid_separation_quantized (hd : 0 < d) (hr : 0 < r) (ha : 0 < a)
    (hS : Separated r S) (he : upper S = ENNReal.ofReal (LP d r)) (hg : SquaredGrid a S) :
    ∃ n : ℕ, 0 < n ∧ r^2 = a * n := by
  obtain ⟨x,hx,y,hy,hn,hxy⟩ := (grid_infinite_contact_centers hd hr ha hS he hg).nonempty
  obtain ⟨n,heq⟩ := hg hx hy hn
  rw [hxy] at heq
  refine ⟨n,Nat.pos_of_ne_zero ?_,heq⟩
  rintro rfl
  simp at heq
  exact hr.ne' heq

#print axioms upper_cover_lower
#print axioms near_centers_density
#print axioms near_centers_outside_density
#print axioms sharp_near_contact_outside
#print axioms sharp_infinite_near_contacts
#print axioms lt_next_grid_radius
#print axioms grid_distance_eq
#print axioms grid_contact_density
#print axioms grid_infinite_contact_centers
#print axioms grid_separation_quantized

end Sharpness.Packing
