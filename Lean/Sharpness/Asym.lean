import Sharpness.LiAnalytic

/-!
# Two-sided radial summation formulas

The physical and frequency coefficients may be signed before addition.
They may live on different shells. Only the final inequality uses signs.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open Function
open scoped SchwartzMap FourierTransform
noncomputable section
namespace Sharpness.Packing.Asym
open HalfMass
variable {d : ℕ} {A B : ℕ → ℝ} {p q : ℕ → Space d}

/-- A two-sided formula on a common index set, allowing different shell radii. -/
def Formula (A B : ℕ → ℝ) (p q : ℕ → Space d) : Prop :=
  ∀ f : 𝓢(Space d, ℂ), IsRadial (f : Space d → ℂ) →
    HasSum (fun n => A n * (f (p n)).re - B n * (𝓕 f (q n)).re) 0

theorem Formula.lower (h : Formula A B p q) {r : ℝ} (hr : 0 < r)
    (hp : p 0 = 0) (hq : q 0 = 0) (ha : 0 < A 0)
    (phys : ∀ n, n ≠ 0 → 0 ≤ A n)
    (spec : ∀ n, n ≠ 0 → 0 ≤ B n)
    (support : ∀ n, n ≠ 0 → A n ≠ 0 → r ≤ ‖p n‖) :
    B 0 / A 0 ≤ LP d r := by
  apply le_csInf (Ratios_nonempty _ hr)
  rintro _ ⟨f,hf,rfl⟩
  have ht := sum_le_hasSum ({0} : Finset ℕ) (by
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    apply neg_nonneg.mpr
    apply sub_nonpos.mpr
    refine le_trans ?_ (mul_nonneg (spec n hn') (hf.nonneg _))
    by_cases hzero : A n = 0
    · simp [hzero]
    exact mul_nonpos_of_nonneg_of_nonpos (phys n hn') (hf.tail _ (support n hn' hzero)))
    (h f hf.radial).neg
  rw [Finset.sum_singleton, hp, hq, neg_zero, neg_nonpos, sub_nonneg] at ht
  rw [div_le_div_iff₀ ha hf.pos, mul_comm _ (A 0)]
  exact ht

theorem Formula.bound (h : Formula A B p q) {r δ : ℝ} (hr : 0 < r)
    (hp : p 0 = 0) (hq : q 0 = 0) (ha : A 0 = 1) (hb : B 0 = 1 + δ)
    (phys : ∀ n, n ≠ 0 → 0 ≤ A n)
    (spec : ∀ n, n ≠ 0 → 0 ≤ B n)
    (support : ∀ n, n ≠ 0 → A n ≠ 0 → r ≤ ‖p n‖) :
    1 + δ ≤ LP d r := by
  simpa only [ha,hb,div_one] using
    h.lower hr hp hq (by rw [ha]; exact one_pos) phys spec support

theorem Formula.strict (h : Formula A B p q) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hp : p 0 = 0) (hq : q 0 = 0) (ha : A 0 = 1) (hb : B 0 = 1 + δ)
    (phys : ∀ n, n ≠ 0 → 0 ≤ A n)
    (spec : ∀ n, n ≠ 0 → 0 ≤ B n)
    (support : ∀ n, n ≠ 0 → A n ≠ 0 → r ≤ ‖p n‖) :
    1 < LP d r :=
  (lt_add_of_pos_right 1 hδ).trans_le (h.bound hr hp hq ha hb phys spec support)

/-- Signed linear combination. Positivity of the individual terms is unnecessary. -/
theorem linear {α : Type*} (s : Finset α) (w : α → ℝ) (a b : α → ℕ → ℝ)
    (h : ∀ i ∈ s, Formula (a i) (b i) p q) :
    Formula (fun n => ∑ i ∈ s, w i * a i n) (fun n => ∑ i ∈ s, w i * b i n) p q := by
  intro f hf
  have hs := hasSum_sum (s := s)
    (f := fun i n => w i * (a i n * (f (p n)).re - b i n * (𝓕 f (q n)).re))
    (a := fun i => w i * 0)
    (fun i hi => (h i hi f hf).mul_left (w i))
  simp only [mul_zero,Finset.sum_const_zero] at hs
  refine hs.congr_fun ?_
  intro n
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub, mul_assoc]

variable {ι κ : Type*}

/-- Signed shell mass, independent of the test function. -/
def mass (m : ι → ℕ) (w : ι → ℝ) (n : ℕ) : ℝ :=
  ∑' i : m ⁻¹' {n}, w i

theorem mass_card (m : ι → ℕ) (n : ℕ) [Finite (m ⁻¹' {n})] :
    mass m (fun _ => 1) n = Nat.card (m ⁻¹' {n}) := by
  let _ := Fintype.ofFinite (m ⁻¹' {n})
  simp [mass, tsum_fintype, Nat.card_eq_fintype_card]

/-- Regroup an absolutely summable radial series. The fibers need not be finite. -/
theorem group_shells {m : ι → ℕ} {w : ι → ℝ} {x : ι → Space d}
    (hm : ∀ i, ‖x i‖^2 = ‖p (m i)‖^2)
    {f : 𝓢(Space d, ℂ)} (hf : IsRadial (f : Space d → ℂ))
    {t : ℝ} (hs : HasSum (fun i => w i * (f (x i)).re) t) :
    HasSum (fun n => mass m w n * (f (p n)).re) t := by
  refine (hs.tsum_fiberwise m).congr_fun ?_
  intro n
  rw [mass,← tsum_mul_right]
  apply tsum_congr
  intro i
  have he : m i = n := i.property
  have hm' := hm i
  rw [he] at hm'
  rw [hf ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hm')]

/-- A raw two-sided identity transfers to shell masses by separate regrouping. -/
theorem regroup {m : ι → ℕ} {n : κ → ℕ} {a : ι → ℝ} {b : κ → ℝ}
    {x : ι → Space d} {y : κ → Space d}
    (hm : ∀ i, ‖x i‖^2 = ‖p (m i)‖^2) (hn : ∀ j, ‖y j‖^2 = ‖q (n j)‖^2)
    (h : ∀ f : 𝓢(Space d, ℂ), IsRadial (f : Space d → ℂ) → ∃ t : ℝ,
      HasSum (fun i => a i * (f (x i)).re) t ∧ HasSum (fun j => b j * (𝓕 f (y j)).re) t) :
    Formula (mass m a) (mass n b) p q := by
  intro f hf
  have hh : IsRadial ((𝓕 f : 𝓢(Space d, ℂ)) : Space d → ℂ) := by
    rw [SchwartzMap.fourier_coe]
    exact radial_fourier hf
  obtain ⟨t,ha,hb⟩ := h f hf
  have hs := (group_shells hm hf ha).sub (group_shells hn hh hb)
  rwa [sub_self] at hs

#print axioms Formula.lower
#print axioms Formula.bound
#print axioms Formula.strict
#print axioms linear
#print axioms mass_card
#print axioms group_shells
#print axioms regroup
end Sharpness.Packing.Asym
