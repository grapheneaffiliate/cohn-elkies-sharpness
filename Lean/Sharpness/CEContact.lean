import Sharpness.CEScale
import Sharpness.CECross

/-!
# Near contacts for an arbitrary equality packing

Deleting a finite set leaves the upper density unchanged in positive
dimension. A separated set has only finitely many centers in a bounded
region. Strict decrease of the linear-programming bound with separation
therefore forces arbitrarily distant near contacts under equality.
-/

set_option autoImplicit false
namespace Sharpness.Packing

open Filter MeasureTheory HalfMass
open scoped Topology

variable {d : ℕ} {r : ℝ} {S T : Set (Space d)}

theorem upper_mono (h : S ⊆ T) : upper S ≤ upper T := by
  refine limsup_le_limsup (Eventually.of_forall ?_)
  intro R
  exact ENNReal.div_le_div_right
    (ENat.toENNReal_mono (Set.encard_le_encard (Set.inter_subset_inter h Set.Subset.rfl))) _

theorem upper_union_le (S T : Set (Space d)) :
    upper (S ∪ T) ≤ upper S + upper T := by
  unfold upper
  refine le_trans (limsup_le_limsup ?_) (ENNReal.limsup_add_le _ _)
  apply Eventually.of_forall
  intro R
  rw [Pi.add_apply, ← ENNReal.add_div, ← ENat.toENNReal_add, Set.union_inter_distrib_right]
  exact ENNReal.div_le_div_right (ENat.toENNReal_mono (Set.encard_union_le _ _)) _

theorem volume_ball_top (hd : 0 < d) :
    Tendsto (fun R : ℝ => volume (Metric.ball (0 : Space d) R)) atTop (𝓝 ⊤) := by
  have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (R^d)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop hd.ne')
  let C := volume (Metric.ball (0 : Space d) 1)
  have hc : C ≠ 0 := (Metric.measure_ball_pos volume (0 : Space d) one_pos).ne'
  have hu := ENNReal.Tendsto.mul_const (b := C) ht (Or.inl (by simp))
  rw [ENNReal.top_mul hc] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [Measure.addHaar_ball_of_pos volume _ hR, show Module.finrank ℝ (Space d) = d by simp [Space]]

theorem upper_finite (hd : 0 < d) (hS : S.Finite) : upper S = 0 := by
  let V := fun R : ℝ => volume (Metric.ball (0 : Space d) R)
  have hi : Tendsto (fun R => (V R)⁻¹) atTop (𝓝 0) := by
    rw [← ENNReal.inv_top]
    exact tendsto_inv_iff.mpr (volume_ball_top hd)
  have hfin : (S.encard : ENNReal) ≠ ⊤ := ENat.toENNReal_ne_top.mpr hS.encard_lt_top.ne
  have ht := ENNReal.Tendsto.const_mul hi (Or.inr hfin)
  rw [mul_zero] at ht
  apply le_antisymm _ (show 0 ≤ upper S from bot_le)
  rw [← ht.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall ?_)
  intro R
  exact ENNReal.div_le_div_right (ENat.toENNReal_mono
    (Set.encard_le_encard Set.inter_subset_left)) _

theorem upper_sdiff_finite (hd : 0 < d) (hT : T.Finite) :
    upper (S \ T) = upper S := by
  refine le_antisymm (upper_mono Set.sdiff_subset) ?_
  have h : S ⊆ (S \ T) ∪ T := by intro x hx; by_cases ht : x ∈ T <;> simp [hx,ht]
  have he := (upper_mono h).trans (upper_union_le _ _)
  rwa [upper_finite hd hT, add_zero] at he

theorem separated_locally_finite (hr : 0 < r) (hS : Separated r S)
    (hb : Bornology.IsBounded T) : (S ∩ T).Finite := by
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp
    hb.isCompact_closure.totallyBounded (r/2) (half_pos hr)
  have small (z : Space d) : (S ∩ Metric.ball z (r/2)).Subsingleton := by
    intro x hx y hy
    by_contra hn
    have hxy := hS hx.1 hy.1 hn
    have hxz := Metric.mem_ball.mp hx.2
    have hyz := Metric.mem_ball.mp hy.2
    linarith [dist_triangle_right x y z]
  have hf : (⋃ z ∈ t, S ∩ Metric.ball z (r/2)).Finite :=
    ht.biUnion (fun z _ => (small z).finite)
  refine hf.subset ?_
  intro x hx
  obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (hcov (subset_closure hx.2))
  exact Set.mem_iUnion₂.mpr ⟨z,hz,hx.1,hxz⟩

theorem upper_sdiff_bounded (hd : 0 < d) (hr : 0 < r) (hS : Separated r S)
    (hb : Bornology.IsBounded T) : upper (S \ T) = upper S := by
  have he : S \ T = S \ (S ∩ T) := by ext; simp
  rw [he]
  exact upper_sdiff_finite hd (separated_locally_finite hr hS hb)

theorem lp_strict_anti (hd : 0 < d) (hr : 0 < r) {s : ℝ} (hs : r < s) :
    LP d s < LP d r := by
  have hp := hr.trans hs
  rw [lp_scale d r s hr hp]
  exact mul_lt_of_lt_one_left (lp_pos d hr)
    (pow_lt_one₀ (div_pos hr hp).le ((div_lt_one hp).mpr (by simpa using hs)) hd.ne')

theorem near_contact (hd : 0 < d) (hr : 0 < r)
    (hc : ∀ u : ℝ, 0 < u → Comparison d u)
    (he : upper S = ENNReal.ofReal (LP d r)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y < r+ε := by
  by_contra! h
  have hs : Separated (r+ε) S := fun _ hx _ hy hn => h _ hx _ hy hn
  have hu : upper S ≤ density d (r+ε) :=
    le_iSup_of_le S (le_iSup_of_le hs le_rfl)
  have hp : 0 < r+ε := add_pos hr hε
  have hb := hu.trans (upper_bound (hc _ hp) (Ratios_nonempty _ hp))
  rw [he] at hb
  exact ((ENNReal.ofReal_lt_ofReal_iff (lp_pos d hr)).mpr
    (lp_strict_anti hd hr (by linarith : r < r+ε))).not_ge hb

theorem near_contact_outside (hd : 0 < d) (hr : 0 < r)
    (hc : ∀ u : ℝ, 0 < u → Comparison d u) (hS : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r)) (ε : ℝ) (hε : 0 < ε)
    (hb : Bornology.IsBounded T) :
    ∃ x ∈ S \ T, ∃ y ∈ S \ T, x ≠ y ∧ r ≤ dist x y ∧ dist x y < r+ε := by
  obtain ⟨x,hx,y,hy,hxy,hu⟩ := near_contact hd hr hc
    ((upper_sdiff_bounded hd hr hS hb).trans he) ε hε
  exact ⟨x,hx,y,hy,hxy,hS hx.1 hy.1 hxy,hu⟩

/-- The band may shrink arbitrarily without giving an attained distance. -/
theorem infinite_near_contacts (hd : 0 < d) (hr : 0 < r)
    (hc : ∀ u : ℝ, 0 < u → Comparison d u) (hS : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r)) (ε : ℝ) (hε : 0 < ε) :
    {p : Space d × Space d | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
      r ≤ dist p.1 p.2 ∧ dist p.1 p.2 < r+ε}.Infinite := by
  intro hfin
  obtain ⟨x,hx,y,hy,hxy,hl,hu⟩ :=
    near_contact_outside hd hr hc hS he ε hε (hfin.image Prod.fst).isBounded
  exact hx.2 ⟨(x,y),⟨hx.1,hy.1,hxy,hl,hu⟩,rfl⟩

#print axioms upper_mono
#print axioms upper_union_le
#print axioms volume_ball_top
#print axioms upper_finite
#print axioms upper_sdiff_finite
#print axioms separated_locally_finite
#print axioms upper_sdiff_bounded
#print axioms lp_strict_anti
#print axioms near_contact
#print axioms near_contact_outside
#print axioms infinite_near_contacts

end Sharpness.Packing
