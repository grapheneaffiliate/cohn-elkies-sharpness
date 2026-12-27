import Sharpness.CEFixedOff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! One scalar, absolutely weighted sum detects the geometric obstruction.
The kernel is exp(-πu) sin²(πu/2) at squared distance u. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter
open scoped Real
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {r B ε : ℝ}

def gridKernel (u : ℝ) : ℝ := Real.exp (-π*u) * Real.sin (π*u/2)^2

def gridEnergy (s : Finset (Space d)) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, gridKernel (dist x y ^ 2)

theorem kernel_nonneg (u : ℝ) : 0 ≤ gridKernel u := by unfold gridKernel; positivity

theorem kernel_even (n : ℕ) : gridKernel (2*n) = 0 := by
  unfold gridKernel
  rw [show π*(2*n)/2 = n*π by ring, Real.sin_nat_mul_pi]
  simp

theorem rounded_sine {u : ℝ} (hu : 0 ≤ u) :
    ∃ n : ℕ, |u-2*n| ≤ |Real.sin (π*u/2)| := by
  let n := ⌊u/2+1/2⌋₊
  have hn : |u-2*n| ≤ 1 := by
    have ha : (n:ℝ) ≤ u/2+1/2 := Nat.floor_le (by positivity)
    have hb : u/2+1/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : |π*u/2-n*π| = π/2*|u-2*n| := by
    rw [show π*u/2-n*π = π/2*(u-2*n) by ring, abs_mul,abs_of_pos Real.pi_div_two_pos]
  have h := Real.mul_abs_le_abs_sin (show |π*u/2-n*π| ≤ π/2 by
    rw [he]
    exact mul_le_of_le_one_right Real.pi_div_two_pos.le hn)
  rw [he,← mul_assoc, show 2 / π * (π / 2) = 1 by field_simp,one_mul,
    Real.sin_sub_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  exact ⟨n,h⟩

theorem kernel_lower (hε : 0 < ε) {x y : Space d} (h : ShortOff B ε x y) :
    Real.exp (-π * B^2) * ε^2 ≤ gridKernel (dist x y ^ 2) := by
  have hd := h.1
  obtain ⟨n,hn⟩ := rounded_sine (sq_nonneg (dist x y))
  have hw : ε < |Real.sin (π * dist x y ^ 2 / 2)| := (h.2 n).trans_le hn
  have hl : ε^2 ≤ Real.sin (π * dist x y ^ 2 / 2)^2 := by
    simpa using pow_le_pow_left₀ hε.le hw.le 2
  have he : -π * B^2 ≤ -π * dist x y ^ 2 :=
    mul_le_mul_of_nonpos_left (pow_le_pow_left₀ dist_nonneg hd.le 2) (neg_nonpos.mpr Real.pi_pos.le)
  exact mul_le_mul (Real.exp_le_exp.mpr he) hl (sq_nonneg _) (Real.exp_pos _).le

theorem matching_energy (hε : 0 < ε) {s : Finset (Space d)} (h : LargeMatching B ε s) :
    (s.card:ℝ) * (Real.exp (-π * B^2) * ε^2 / 5) < gridEnergy s := by
  obtain ⟨u,hu,hn,τ,ht⟩ := h
  let c := Real.exp (-π * B^2) * ε^2
  have hc : 0 < c := by unfold c; positivity
  let g (x : Space d) := ∑ y ∈ s, gridKernel (dist x y ^ 2)
  have hl : ∀ x ∈ u, c ≤ g x := by
    intro x hx
    obtain ⟨hm,_,_,ho⟩ := ht x hx
    exact (kernel_lower hε ho).trans (Finset.single_le_sum
      (f := fun y => gridKernel (dist x y ^ 2)) (fun _ _ => kernel_nonneg _) (hu hm))
  calc
    _ = (s.card:ℝ)/5 * c := by unfold c; ring
    _ < u.card * c := mul_lt_mul_of_pos_right hn hc
    _ = ∑ _ ∈ u, c := by simp
    _ ≤ ∑ x ∈ u, g x := Finset.sum_le_sum hl
    _ ≤ gridEnergy s := Finset.sum_le_sum_of_subset_of_nonneg hu
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => kernel_nonneg _)

theorem grid_energy_gap (hr : 0 < r) (h : ¬ Patches d r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ ball 0 R) →
      Separated r (s : Set (Space d)) →
      15/16 * vol d R < s.card → (s.card:ℝ) * c < gridEnergy s := by
  obtain ⟨B,ε,_,hε,hfix⟩ := uniform_obstruction hr h
  refine ⟨Real.exp (-π*B^2)*ε^2/5,by positivity,?_⟩
  filter_upwards [hfix] with R H
  exact fun s hb hs hn => matching_energy hε (H s hb hs hn)

def SmallEnergy (d : ℕ) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ T : ℝ, ∃ R : ℝ, T < R ∧ ∃ s : Finset (Space d),
    (∀ x ∈ s, x ∈ ball 0 R) ∧ Separated r (s : Set (Space d)) ∧
    15/16 * vol d R < s.card ∧ gridEnergy s ≤ (s.card:ℝ) * c

theorem energy_patches (hr : 0 < r) (h : SmallEnergy d r) : Patches d r := by
  by_contra hn
  obtain ⟨c,hc,hh⟩ := grid_energy_gap hr hn
  obtain ⟨T,hT⟩ := eventually_atTop.1 hh
  obtain ⟨R,hR,s,hb,hs,hn',hle⟩ := h c hc T
  exact (hT R hR.le s hb hs hn').not_ge hle

theorem grid_energy_zero {S : Set (Space d)} (hg : SquaredGrid 2 S)
    {s : Finset (Space d)} (hs : (s : Set (Space d)) ⊆ S) : gridEnergy s = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  by_cases h : x = y
  · simpa [h] using kernel_even 0
  obtain ⟨n,hn⟩ := hg (hs hx) (hs hy) h
  rw [hn]
  exact kernel_even _

theorem patches_iff_energy (hd : 0 < d) :
    Patches d (unitRadius d) ↔ SmallEnergy d (unitRadius d) := by
  refine ⟨?_,energy_patches (unitRadius_pos d)⟩
  intro hp c hc T
  obtain ⟨S,⟨hs,hu,_⟩,hg⟩ := (patches_iff_special_grid hd).mp hp
  have hr := unitRadius_pos d
  obtain ⟨R,s,hR,hsub,hsep,hb,hn⟩ := within_windows hr hs
    (by rw [hu,lp_unit d hd,ENNReal.ofReal_one]) (1/16) (by norm_num) (by norm_num) T
  rw [lp_unit d hd, mul_one, show (1:ℝ)-1/16=15/16 by norm_num] at hn
  refine ⟨R,hR,s,hb,hsep,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (vol_mono d (le_add_of_nonneg_right hr.le))
      (by norm_num : (0:ℝ) ≤ 15/16)).trans_lt hn
  · rw [grid_energy_zero hg hsub]
    positivity

#print axioms kernel_even
#print axioms rounded_sine
#print axioms kernel_lower
#print axioms matching_energy
#print axioms grid_energy_gap
#print axioms energy_patches
#print axioms grid_energy_zero
#print axioms patches_iff_energy
end Sharpness.Packing
