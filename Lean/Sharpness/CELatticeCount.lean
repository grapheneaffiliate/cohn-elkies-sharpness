import Sharpness.CELimit
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Upper number density in a lattice coset

A finite set in a ball determines distinct lattice translates of a bounded
fundamental cell inside a uniformly enlarged ball. The estimate uses the
exact volume identity for the fundamental domain and works in dimension zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric Module ZSpan
open scoped Pointwise
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ}

variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A single bounded fundamental cell supplies a uniform finite-window estimate. -/
theorem lattice_window (z : Space d) :
    ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, ∀ s : Finset (Space d),
      (∀ x ∈ s, x - z ∈ L) → (∀ x ∈ s, x ∈ ball (0 : Space d) R) →
      (s.card : ℝ) * ZLattice.covolume L volume ≤
        (volume (ball (0 : Space d) (R+a))).toReal := by
  let b := Module.Free.chooseBasis ℤ L
  let F := fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp
    (show Bornology.IsBounded F from fundamentalDomain_isBounded _)
  let a := max M 1 + ‖z‖
  have ha : 0 < a := add_pos_of_pos_of_nonneg (lt_max_of_lt_right one_pos) (norm_nonneg z)
  refine ⟨a,ha,?_⟩
  intro R s hs hb
  let B := ball (0 : Space d) (R+a)
  let g : s → L := fun x => -⟨_, hs x x.property⟩
  have hg : Function.Injective g := by
    intro x y he
    have ee : (x:Space d) - z = (y:Space d) - z :=
      congrArg Subtype.val (neg_injective he)
    exact Subtype.ext (sub_left_inj.mp ee)
  have hsub (x : s) : F ⊆ g x +ᵥ B := by
    intro y hy
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change -(-((x : Space d)-z)) + y ∈ ball (0 : Space d) (R+a)
    rw [neg_neg, mem_ball, dist_zero_right]
    have hx : ‖(x:Space d)‖ < R := by simpa using hb x x.property
    unfold a
    linarith only [hx, hM y hy, le_max_left M (1 : ℝ), norm_sub_le (x:Space d) z,
      norm_add_le ((x:Space d)-z) y]
  have : MeasurableVAdd L (Space d) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space d))
  have : VAddInvariantMeasure L (Space d) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
  have hi : (s.card : ENNReal) * volume F ≤ volume B := by
    calc
      _ = ∑' _x : s, volume F := by simp [tsum_fintype]
      _ = ∑' x : s, volume ((g x +ᵥ B) ∩ F) := by
        exact tsum_congr fun x => congrArg volume (Set.inter_eq_self_of_subset_right (hsub x)).symm
      _ ≤ ∑' h : L, volume ((h +ᵥ B) ∩ F) :=
        tsum_comp_le_tsum_of_injective hg (fun h => volume ((h +ᵥ B) ∩ F))
      _ = volume B := (hF.measure_eq_tsum B).symm
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def] using
    ENNReal.toReal_mono (show volume B ≠ ⊤ from measure_ball_lt_top.ne) hi

#print axioms lattice_window

/-- Every subset of one translate of a full lattice has upper number density
at most the reciprocal of its covolume. -/
theorem upper_le_inv_covolume {S : Set (Space d)} (z : Space d)
    (hs : ∀ x ∈ S, x - z ∈ L) :
    upper S ≤ ENNReal.ofReal (1 / ZLattice.covolume L volume) := by
  obtain ⟨a,ha,hw⟩ := lattice_window L z
  have hp := ZLattice.covolume_pos L volume
  refine window_limit d a ha S _ (one_div_pos.mpr hp) ?_
  intro ε hε
  apply Eventually.of_forall
  intro R s hsub
  have hv := hw R s (fun x hx => hs x (hsub hx).1) (fun _ hx => (hsub hx).2)
  calc
    _ ≤ 1 / ZLattice.covolume L volume *
        (volume (ball (0 : Space d) (R+a))).toReal := by
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hp).mpr hv
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (one_div_pos.mpr hp).le (by simpa using hε.le))
      ENNReal.toReal_nonneg

theorem covolume_le_one {S : Set (Space d)} (z : Space d)
    (hs : ∀ x ∈ S, x - z ∈ L) (he : upper S = 1) :
    ZLattice.covolume L volume ≤ 1 := by
  have h := upper_le_inv_covolume L z hs
  rw [he, ENNReal.one_le_ofReal, le_div_iff₀ (ZLattice.covolume_pos L volume), one_mul] at h
  exact h

#print axioms upper_le_inv_covolume
#print axioms covolume_le_one

end Sharpness.Packing
