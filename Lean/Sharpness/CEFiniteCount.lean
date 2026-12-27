import Sharpness.CELatticeCount
import Sharpness.CEGrid

/-!
# Finite coset windows and their difference sets

The ambient ball for lattice translates is centered at the negative of the
coset representative. This removes the dependence of the radius on that
representative. If a vector is missing from the difference set, translating
by it produces a disjoint second copy in a controlled enlargement.
-/

set_option autoImplicit false
open MeasureTheory Metric
open scoped Pointwise
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {a R r : ℝ}
variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem lattice_finite_bound (F : Set (Space d)) (hF : IsAddFundamentalDomain L F volume)
    (hb : F ⊆ closedBall (0 : Space d) a) (z : Space d) (s : Finset (Space d))
    (hs : ∀ x ∈ s, x-z ∈ L) (hball : ∀ x ∈ s, x ∈ ball (0 : Space d) R) :
    (s.card : ℝ) * ZLattice.covolume L volume ≤ vol d (R+a) := by
  let B := ball (-z) (R+a)
  let g : s → L := fun x => -⟨_,hs x x.property⟩
  have hg : Function.Injective g := by
    intro x y he
    have ee : (x : Space d) - z = (y : Space d) - z :=
      congrArg Subtype.val (neg_injective he)
    exact Subtype.ext (sub_left_inj.mp ee)
  have hsub (x : s) : F ⊆ g x +ᵥ B := by
    intro y hy
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change -(-((x : Space d)-z)) + y ∈ ball (-z) (R+a)
    rw [neg_neg,mem_ball,dist_eq_norm,sub_neg_eq_add,
      sub_add_eq_add_sub,sub_add_cancel]
    have hx : ‖(x : Space d)‖ < R := by simpa using hball x x.property
    have hy' : ‖y‖ ≤ a := by simpa using hb hy
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hx hy')
  have : MeasurableVAdd L (Space d) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space d))
  have : VAddInvariantMeasure L (Space d) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
  have hi : (s.card : ENNReal) * volume F ≤ volume (ball (0 : Space d) (R+a)) := by
    calc
      _ = ∑' _x : s, volume F := by simp [tsum_fintype]
      _ = ∑' x : s, volume ((g x +ᵥ B) ∩ F) := by
        exact tsum_congr fun x => congrArg volume (Set.inter_eq_self_of_subset_right (hsub x)).symm
      _ ≤ ∑' h : L, volume ((h +ᵥ B) ∩ F) :=
        tsum_comp_le_tsum_of_injective hg (fun h => volume ((h +ᵥ B) ∩ F))
      _ = volume B := (hF.measure_eq_tsum B).symm
      _ = _ := Measure.addHaar_ball_center volume (-z) (R+a)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF]
  simpa only [vol,ENNReal.toReal_mul,ENNReal.toReal_natCast,measureReal_def] using
    ENNReal.toReal_mono measure_ball_lt_top.ne hi

/-- Having more than half the enlarged volume in fundamental cells suffices. -/
theorem dense_window_differences_of_double
    (F : Set (Space d)) (hF : IsAddFundamentalDomain L F volume)
    (hb : F ⊆ closedBall (0 : Space d) a) (z : Space d) (s : Finset (Space d))
    (hs : ∀ x ∈ s, x-z ∈ L) (hball : ∀ x ∈ s, x ∈ ball (0 : Space d) R)
    (hr : 0 ≤ r)
    (hcard : vol d (R+r+a) < ((s.card : ℝ) + s.card) * ZLattice.covolume L volume)
    {v : Space d} (hv : v ∈ L) (hnorm : ‖v‖ ≤ r) :
    v ∈ differences (s : Set (Space d)) := by
  classical
  by_contra hmiss
  let e := (Equiv.addLeft v).toEmbedding
  have he (x : Space d) : e x = v + x := rfl
  have hdis : Disjoint s (s.map e) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx'
    exact hmiss ⟨_,hx,y,hy,by rw [he,add_sub_cancel_right]⟩
  have hu : ∀ x ∈ s ∪ s.map e, x-z ∈ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hs x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    rw [he,add_sub_assoc]
    exact L.add_mem hv (hs y hy)
  have hball' : ∀ x ∈ s ∪ s.map e, x ∈ ball (0 : Space d) (R+r) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ball_subset_ball (le_add_of_nonneg_right hr) (hball x hx)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    have hy' : ‖y‖ < R := by simpa using hball y hy
    rw [he,mem_ball,dist_zero_right,add_comm v]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hy' hnorm)
  have ht := lattice_finite_bound L F hF hb z (s ∪ s.map e) hu hball'
  rw [Finset.card_union_of_disjoint hdis,Finset.card_map,Nat.cast_add] at ht
  exact hcard.not_ge ht

theorem dense_window_differences
    (F : Set (Space d)) (hF : IsAddFundamentalDomain L F volume)
    (hb : F ⊆ closedBall (0 : Space d) a) (z : Space d) (s : Finset (Space d))
    (hs : ∀ x ∈ s, x-z ∈ L) (hball : ∀ x ∈ s, x ∈ ball (0 : Space d) R)
    (hr : 0 < r) (hvol : 1 ≤ ZLattice.covolume L volume)
    (hcard : 1 / Real.sqrt 2 * vol d (R+r+a) < (s.card : ℝ))
    {v : Space d} (hv : v ∈ L) (hnorm : ‖v‖ ≤ r) :
    v ∈ differences (s : Set (Space d)) := by
  have hhalf : (1:ℝ)/2 ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.mpr (by norm_num))
  have hn : (1:ℝ)/2 * vol d (R+r+a) < s.card :=
    (mul_le_mul_of_nonneg_right hhalf ENNReal.toReal_nonneg).trans_lt hcard
  have hdouble : vol d (R+r+a) < (s.card:ℝ) + s.card := by linarith
  exact dense_window_differences_of_double L F hF hb z s hs hball hr.le
    (hdouble.trans_le (le_mul_of_one_le_right (by positivity) hvol)) hv hnorm

#print axioms lattice_finite_bound
#print axioms dense_window_differences_of_double
#print axioms dense_window_differences

end Sharpness.Packing
