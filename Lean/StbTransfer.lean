import StbFailure

/-! An observation centered inside the smaller ball sees the same configuration in the padded sample. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem fits_transfer (hs : (s : Set (Space d)) = S ∩ ball 0 (R+T))
    (hx : x ∈ ball (0 : Space d) R)
    (hf : Fits r T ε (viewed x (s : Set (Space d)))) :
    Fits r T ε (viewed x S) := by
  obtain ⟨h,Y,hY,hc⟩ := hf
  refine ⟨h,Y,hY,?_,?_⟩
  · intro y hy ht
    obtain ⟨z,hz,hz'⟩ := hc.1 y hy ht
    exact ⟨z,(hs.subset (mem_viewed.mp hz)).1,hz'⟩
  intro y hy ht
  have hm : y+x ∈ ball (0 : Space d) (R+T) := by
    rw [mem_ball,dist_zero_right] at hx ⊢
    linarith [norm_add_le y x]
  exact hc.2 y (hs.symm.subset ⟨hy,hm⟩) ht

theorem frequent_dense (hr : 0 < r) (hs : Separated r S)
    (hu : upper S = ENNReal.ofReal (LP d r))
    (ha : 0 < a) (ha' : a < LP d r) :
    ∃ᶠ R : ℝ in atTop, a * vol d R < number S R := by
  by_contra h
  have hh : ∀ᶠ R : ℝ in atTop, number S R ≤ a * vol d R := by
    simpa [not_frequently] using h
  have hl : upper S ≤ ENNReal.ofReal a := by
    apply window_limit d 1 one_pos S a ha
    intro ε hε
    filter_upwards [hh] with R hR
    intro s ht
    have hv : 0 ≤ vol d R := ENNReal.toReal_nonneg
    exact ((count_lower hr hs ht).trans hR).trans (mul_le_mul
      (le_mul_of_one_le_right ha.le (by linarith : 1 ≤ 1+ε))
      (vol_mono _ (by linarith)) hv (by positivity))
  rw [hu, ENNReal.ofReal_le_ofReal_iff ha.le] at hl
  exact ha'.not_ge hl

theorem count_sandwich (hd : 0 < d) (hr : 0 < r) (hT : 0 < T)
    (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a < LP d r ∧ ∀ᶠ R : ℝ in atTop,
      ∀ S : Set (Space d), Separated r S → a * vol d R < number S R →
        (LP d r-δ)*vol d (R+T) ≤ number S (R+T) ∧ number S (R+T) ≤ 8*number S R := by
  let D := LP d r
  have hp : 0 < D := lp_pos d hr
  let b := max (D-δ) (D/2)
  have hb : 0 < b := (half_pos hp).trans_le (le_max_right _ _)
  have hb' : b < D := max_lt (by linarith) (half_lt_self hp)
  obtain ⟨a,ha,ha'⟩ := exists_between hb'
  refine ⟨a,hb.trans ha,ha',?_⟩
  have hu := uniform (d:=d) hd hr (show LP d r < 2*D by change D < _; linarith)
  have hv := (tendsto_atTop_add_const_right _ T (tendsto_id (α:=ℝ))).eventually hu
  filter_upwards [volume_padding d T hT hb ha, volume_padding d T hT
    (show 0 < 2*D by positivity) (show 2*D < 4*D by linarith), hv,
    eventually_gt_atTop (0:ℝ)] with R h₁ h₂ h₃ hR
  intro X hs hn
  have hV := volume_pos d hR
  have hx := (mul_le_mul_of_nonneg_right ((le_max_right (D-δ) (D/2)).trans ha.le) hV.le)
  constructor
  · obtain ⟨s,h,hn'⟩ := count_finite hr hs R
    have hm : number X R ≤ number X (R+T) := hn' ▸ count_lower hr hs
      (s:=s) (R:=R+T) (h.subset.trans
        (Set.inter_subset_inter_right _ (ball_subset_ball (by linarith))))
    exact (mul_le_mul_of_nonneg_right (le_max_left (D-δ) (D/2))
      (volume_pos d (add_pos hR hT)).le).trans (h₁.le.trans (hn.le.trans hm))
  exact ((h₃ X hs).trans h₂.le).trans (by linarith)

#print axioms fits_transfer
#print axioms frequent_dense
#print axioms count_sandwich
end Sharpness.Packing.Stability
