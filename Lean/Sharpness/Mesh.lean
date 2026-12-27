import Sharpness.Zeros

/-!
# Uniform lower densities from an eventual mesh

Discard a finite prefix and index the remaining squared radii by ℕ.
No lower gap bound or periodicity is needed. The common order may
exceed two.
-/

set_option autoImplicit false
open Function MeromorphicOn Metric Real Set Filter

namespace Sharpness

theorem finite_order {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hn : ∃ w, F w ≠ 0)
    (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  obtain ⟨w, hw⟩ := hn
  apply (analytic_on hf univ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ w) (mem_univ z)
  rw [(hf.analyticAt w).analyticOrderAt_eq_zero.mpr hw]
  simp

theorem order_le_mass {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hn : ∃ w, F w ≠ 0)
    {c z : ℂ} {r : ℝ} (hz : z ∈ closedBall c |r|) {p : ℕ} (hp : p ≤ analyticOrderAt F z) :
    (p : ℝ) ≤ mass F c r z := by
  obtain ⟨n, heq⟩ := ENat.ne_top_iff_exists.mp (finite_order hf hn z)
  rw [← heq] at hp
  have h : p ≤ n := by exact_mod_cast hp
  rw [mass, (analytic_on hf _).divisor_apply hz, ← heq]
  simpa using (show (p : ℝ) ≤ n by exact_mod_cast h)

theorem sum_le_finite_mass {ι : Type*} {g : ι → ℝ} (hg : HasFiniteSupport g)
    (h : ∀ z, 0 ≤ g z) (s : Finset ι) :
    ∑ z ∈ s, g z ≤ ∑ᶠ z, g z := by
  classical
  let S := s ∪ hg.toFinset
  have hS : support g ⊆ (S : Set ι) := by
    intro z hz
    exact Finset.mem_union.mpr (.inr (hg.mem_toFinset.mpr hz))
  rw [finsum_eq_sum_of_support_subset g hS]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ => h z)

theorem count_points {F : ℂ → ℂ} (hf : Differentiable ℂ F) (hn : ∃ w, F w ≠ 0)
    {x r : ℝ} {p : ℕ} (s : Finset ℂ)
    (hs : ∀ z ∈ s, z.im = 0 ∧ 0 < z.re ∧ z ∈ closedBall (x : ℂ) |r| ∧
      p ≤ analyticOrderAt F z) :
    (s.card : ℝ) * p ≤ positiveCount F x r := by
  let g := fun z : ℂ => if z.im = 0 ∧ 0 < z.re then mass F x r z else 0
  have hg : HasFiniteSupport g := by
    refine (mass_finite F x r).subset ?_
    intro z hz
    simp only [mem_support, ne_eq] at hz ⊢
    intro h
    apply hz
    simp [g, h]
  have h : ∀ z, 0 ≤ g z := by
    intro z
    unfold g
    split
    · exact mass_nonneg hf _ _ _
    · exact le_rfl
  refine le_trans ?_ (sum_le_finite_mass hg h s)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨hi, hr, hm, hp⟩ := hs z hz
  simpa [g, hi, hr] using order_le_mass hf hn hm hp

/-- A strictly increasing unbounded sequence of positive numbers
with successive differences at most A. -/
structure Mesh (t : ℕ → ℝ) (A : ℝ) : Prop where
  first : 0 < t 0
  strict : StrictMono t
  unbounded : ∀ u : ℝ, ∃ i, u ≤ t i
  gap : ∀ i, t (i+1) ≤ t i + A

theorem Mesh.start {t : ℕ → ℝ} {A : ℝ} (h : Mesh t A) {u : ℝ} (hu : 0 ≤ u) :
    ∃ i, u ≤ t i ∧ t i ≤ u + max (t 0) A := by
  classical
  have he := h.unbounded u
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  cases hi : Nat.find he with
  | zero => exact (le_max_left _ _).trans (le_add_of_nonneg_left hu)
  | succ i =>
    have hlt := not_le.mp (Nat.find_min he (show i < Nat.find he by omega))
    exact (h.gap _).trans (add_le_add hlt.le (le_max_right _ _))

theorem Mesh.span {t : ℕ → ℝ} {A : ℝ} (h : Mesh t A) (i j : ℕ) :
    t (i + j) ≤ t i + j * A := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    exact (h.gap _).trans (by linarith only [ih])

theorem Mesh.points {t : ℕ → ℝ} {A p a : ℝ} (h : Mesh t A) (hA : 0 < A)
    (hp : 0 < p) (ha : 0 < a) (ha' : a < p / A) :
    ∃ L : ℝ, 0 < L ∧ ∀ x r : ℝ, L ≤ r → r ≤ x →
      ∃ N i : ℕ, 2 * a * r ≤ N * p ∧
        ∀ j < N, x - r ≤ t (i+j) ∧ t (i+j) ≤ x + r := by
  let C := max (t 0) A
  have hc : 0 < C := hA.trans_le (le_max_right _ _)
  have hd : 0 < 2 * (p - a * A) := mul_pos (by norm_num) (sub_pos.mpr ((lt_div_iff₀ hA).mp ha'))
  let L := C * p / (2 * (p - a * A))
  have hL : 0 < L := div_pos (mul_pos hc hp) hd
  refine ⟨L, hL, ?_⟩
  intro x r hr hx
  have hR := hL.trans_le hr
  have hmain := (div_le_iff₀ hd).mp hr
  obtain ⟨i, hi, hi'⟩ := h.start (sub_nonneg.mpr hx)
  let N := ⌊2 * a * r / p⌋₊ + 1
  have hN : 2 * a * r ≤ (N : ℝ) * p := by
    apply (div_le_iff₀ hp).mp
    simpa [N] using (Nat.lt_floor_add_one (2 * a * r / p)).le
  refine ⟨N, i, hN, ?_⟩
  intro j hj
  refine ⟨hi.trans (h.strict.monotone (Nat.le_add_right _ _)), ?_⟩
  have hj' : (j : ℝ) ≤ 2 * a * r / p :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans (Nat.floor_le (by positivity))
  have hspan : C + j * A ≤ 2 * r := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hmain, mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hj') hA.le]
  refine (h.span i j).trans ?_
  change t i ≤ x - r + C at hi'
  linarith only [hspan, hi']

theorem Mesh.density {F : ℂ → ℂ} {t : ℕ → ℝ} {A : ℝ} {p : ℕ}
    (h : Mesh t A) (hA : 0 < A) (hp : 0 < p)
    (hf : Differentiable ℂ F) (hn : ∃ w, F w ≠ 0)
    (ho : ∀ i, p ≤ analyticOrderAt F (t i)) :
    LowerDensity F (p / A) := by
  classical
  intro a ha ha'
  obtain ⟨L, hL, pts⟩ := h.points hA (show (0 : ℝ) < p by exact_mod_cast hp) ha ha'
  refine ⟨L, hL, ?_⟩
  intro x r hr hx
  have hR := hL.trans_le hr
  obtain ⟨N, i, hN, inside⟩ := pts x r hr hx
  let u := fun j : ℕ => (t (i+j) : ℂ)
  have hinj : Injective u := by
    intro j k hjk
    exact Nat.add_left_cancel (h.strict.injective (Complex.ofReal_injective hjk))
  let s := (Finset.range N).image u
  have hcard : s.card = N := by
    unfold s
    rw [ Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hpts : ∀ z ∈ s, z.im = 0 ∧ 0 < z.re ∧ z ∈ closedBall (x : ℂ) |r| ∧
      p ≤ analyticOrderAt F z := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨Complex.ofReal_im _, ?_, ?_, ho _⟩
    · exact h.first.trans_le (h.strict.monotone (Nat.zero_le _))
    · obtain ⟨hl, hu⟩ := inside _ (Finset.mem_range.mp hj)
      dsimp [u]
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, abs_le]
      constructor <;> linarith only [hl, hu]
  have hc := count_points hf hn s hpts
  rw [hcard] at hc
  exact hN.trans hc

theorem one_le_order {F : ℂ → ℂ} (hf : Differentiable ℂ F) {z : ℂ}
    (hzero : F z = 0) : ((1:ℕ) : ℕ∞) ≤ analyticOrderAt F z := by
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt z)]
  intro i hi
  have : i = 0 := by omega
  simpa [this] using hzero

theorem two_le_order {F : ℂ → ℂ} (hf : Differentiable ℂ F) {z : ℂ}
    (hzero : F z = 0) (hflat : deriv F z = 0) : ((2:ℕ) : ℕ∞) ≤ analyticOrderAt F z := by
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.analyticAt z)]
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simpa using hzero
  · simpa using hflat

theorem Mesh.clamped {F : ℂ → ℂ} {t : ℕ → ℝ} {A : ℝ} (h : Mesh t A) (hA : 0 < A)
    (hf : Differentiable ℂ F) (hn : ∃ w, F w ≠ 0)
    (hz : ∀ i, F (t i) = 0 ∧ deriv F (t i) = 0) :
    LowerDensity F (2 / A) := by
  simpa using h.density hA (by decide : 0 < (2:ℕ)) hf hn
    (fun i => two_le_order hf (hz i).1 (hz i).2)

end Sharpness

#print axioms Sharpness.order_le_mass
#print axioms Sharpness.count_points
#print axioms Sharpness.Mesh.points
#print axioms Sharpness.Mesh.density
#print axioms Sharpness.Mesh.clamped
