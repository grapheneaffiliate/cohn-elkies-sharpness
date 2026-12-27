import InsideTransfer

/-! Dense nearly even configurations extracted from every maximizer, with no lattice hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d n : ℕ} {r R T b a ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem inside_normalized (hd : 3 ≤ d) (hs : Separated (unitRadius d) S)
    (hu : upper S = 1) : Inside (unitRadius d) S := by
  have hp : 0 < d := by omega
  have hr := unitRadius_pos d
  have hl := lp_unit d hp
  have hu' : upper S = ENNReal.ofReal (LP d (unitRadius d)) := by
    rw [hu,hl,ENNReal.ofReal_one]
  have h := (eight_and_twenty_four d hd _ hr).mp (Repeats.sharp hp hr hs hu')
  obtain ⟨e,he⟩ := one_orientation hd hr hs hu'
  obtain ⟨hsep,_,hc,_⟩ := Volume.copies h hr (copy_shape _ e)
  rw [hl,ENNReal.ofReal_one] at hc
  intro b hb hb' a ha T
  obtain ⟨R,hT,hR,s,hsub,hn⟩ := dense_sample _ hc (show 0 < 1+a by positivity) hb hb' T
  rw [← add_assoc] at hn
  refine ⟨R+1,by linarith,by positivity,s.card,hn,
    transfer_sample hr hR hs hsep (copy_grid h e) hsub ?_⟩
  intro ε hε D
  obtain ⟨x,hx,hfar,hnear⟩ := he R ε hR hε D
  exact ⟨x,hx,hfar,hnear.1⟩

/-- The patterns lie in the given set after one fixed rescaling. Every
center of a sampled pattern can be required to avoid any prescribed ball. -/
theorem inside_maximizer (hd : 3 ≤ d) (hr : 0 < r) (hs : Separated r S)
    (hu : upper S = ENNReal.ofReal (LP d r)) :
    Inside (unitRadius d) ((unitRadius d / r) • S) := by
  have hp : 0 < d := by omega
  have ht := unitRadius_pos d
  have ha := div_pos ht hr
  apply inside_normalized hd (separated_scale hr ht hs)
  rw [upper_scale S ha,hu,lp_eq_pow d hp r hr,← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (pow_pos ha d).ne',ENNReal.ofReal_one]

#print axioms inside_normalized
#print axioms inside_maximizer

/-- Existence of one packing with this patch property characterizes
equality of the two optima. The converse need not certify that particular
packing's density. -/
theorem equality_iff_inside (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔
    ∃ S : Set (Space d), Separated r S ∧ Inside (unitRadius d) ((unitRadius d/r) • S) := by
  constructor
  · intro h
    have hm := (eight_and_twenty_four d hd r hr).mp h
    obtain ⟨hs,_,hu,_⟩ := model_witnesses d hm r hr
    exact ⟨_,hs,inside_maximizer hd hr hs hu⟩
  rintro ⟨S,_,h⟩
  exact (equality_iff_finite hd hr).mpr (h.patches (unitRadius_pos d))

theorem actual_examples (h : d = 8 ∨ d = 24) :
    ∃ S : Set (Space d), Separated (unitRadius d) S ∧ upper S = 1 ∧
      Inside (unitRadius d) S := by
  have hp : 0 < d := by omega
  obtain ⟨hs,_,hu,_⟩ := model_witnesses d h _ (unitRadius_pos d)
  rw [lp_unit d hp,ENNReal.ofReal_one] at hu
  exact ⟨_,hs,hu,inside_normalized (by omega) hs hu⟩

theorem no_sixteen_inside (S : Set (Space 16)) : ¬ Inside (unitRadius 16) S := by
  intro h
  have hm := patch_dimensions (by decide : 0 < 16) (h.patches (unitRadius_pos 16))
  omega

#print axioms equality_iff_inside
#print axioms actual_examples
#print axioms no_sixteen_inside

end Sharpness.Packing.Stability
