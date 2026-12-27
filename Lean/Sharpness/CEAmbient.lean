import Sharpness.CESpan
import Sharpness.CEGrid
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! Dense subsets of sparse ambient sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Sharpness.Packing
open Filter Metric MeasureTheory
variable {d : ℕ} {r : ℝ} {S T : Set (Space d)}

theorem hullZ_full (hd : 0 < d) (hr : 0 < r) (hs : Separated r S)
    (he : ENNReal.ofReal (LP d r / 2) < upper S) :
    Submodule.span ℝ (hullZ S : Set (Space d)) = ⊤ := by
  apply top_unique
  rw [← short_span hd hr hs he]
  apply Submodule.span_mono
  rintro _ ⟨x,hx,y,hy,rfl,_⟩
  exact sub_mem_hullZ hx hy

theorem hullZ_lattice (hd : 0 < d) (hr : 0 < r) (hs : Separated r S)
    (he : ENNReal.ofReal (LP d r / 2) < upper S) [DiscreteTopology (hullZ S)] :
    IsZLattice ℝ (hullZ S) := ⟨hullZ_full hd hr hs he⟩

theorem sparse_windows (ht : upper T ≤ 1) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), (s : Set _) ⊆ T ∩ ball 0 R →
      (s.card : ℝ) ≤ 4/3 * vol d R := by
  have h : upper T < ENNReal.ofReal (4/3) := ht.trans_lt (by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num)
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_gt_atTop (0:ℝ)] with R hR hp
  intro s hs
  have hh := (ENNReal.div_le_iff (measure_ball_pos volume (0 : Space d) hp).ne'
    measure_ball_lt_top.ne).mp hR.le
  have hx := (ENat.toENNReal_mono (Set.encard_le_encard hs)).trans hh
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at hx
  have hv : 0 ≤ vol d R := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4/3 * vol d R),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4/3)]
  unfold vol
  rwa [ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem displacements_realized (hS : ENNReal.ofReal (2/3) < upper S) (ht : upper T ≤ 1)
    (hs : S ⊆ T) (v : Space d) (hv : ∀ x ∈ S, x+v ∈ T) :
    v ∈ differences S := by
  classical
  by_contra h
  have low : upper S ≤ ENNReal.ofReal (2/3) := by
    apply window_limit d (‖v‖ + 1) (by positivity) S _ (by norm_num)
    intro ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.1 (sparse_windows ht)
    filter_upwards [eventually_ge_atTop M] with R hR
    intro s hin
    let t := s.image (fun x => x + v)
    have dis : Disjoint t s := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact h ⟨_, (hin hy).1, z, (hin hz).1, by abel⟩
    have hb : ((↑(t ∪ s)) : Set (Space d)) ⊆ T ∩ ball 0 (R+(‖v‖+1)) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        refine ⟨hv z (hin hz).1, ?_⟩
        rw [mem_ball, dist_zero_right]
        have hz' : ‖z‖ < R := by simpa [mem_ball] using (hin hz).2
        linarith [norm_add_le z v]
      · exact ⟨hs (hin hx).1,ball_subset_ball
          (le_add_of_nonneg_right (by positivity : 0 ≤ ‖v‖+1)) (hin hx).2⟩
    have hc : t.card = s.card := Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)
    have he := hM _ (hR.trans (le_add_of_nonneg_right (by positivity : 0 ≤ ‖v‖+1))) _ hb
    rw [Finset.card_union_of_disjoint dis, hc, Nat.cast_add] at he
    have hp : 0 ≤ ε * vol d (R+(‖v‖+1)) := mul_nonneg hε.le ENNReal.toReal_nonneg
    unfold vol at he hp
    linarith only [he,hp]
  exact hS.not_ge low

#print axioms hullZ_full
#print axioms hullZ_lattice
#print axioms sparse_windows
#print axioms displacements_realized

end Sharpness.Packing
