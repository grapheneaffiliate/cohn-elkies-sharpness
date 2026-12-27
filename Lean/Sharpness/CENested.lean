import Sharpness.CEInfinite
import Sharpness.CEPairs

/-! Simultaneous density at finitely many radii by averaging the sum of
their nonnegative normalized deficits over the same center. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Sharpness.Packing
namespace Nested
variable {d : ℕ}

def c (i : ℕ) := 1 - 1 / ((i:ℝ)+2)

theorem c_pos (i : ℕ) : 0 < c i := by
  refine sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr ?_)
  linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem c_inc (i : ℕ) : c i < c (i+1) := by
  simp only [c,Nat.cast_add,Nat.cast_one]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

theorem c_lt (i : ℕ) : c i < 1 := sub_lt_self _ (by positivity)

theorem c_lim : Tendsto c atTop (𝓝 1) := by
  have h0 : Tendsto (fun i : ℕ => (1:ℝ) / (i+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := h0.comp (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun i : ℕ => 1 / ((i:ℝ)+2)) atTop (𝓝 0) := by
    simpa [Function.comp_def,add_assoc,one_add_one_eq_two] using h
  unfold c
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h'

def slack (i : ℕ) : ℝ := (c (i+1)-c i) / (2*((i:ℝ)+2))

theorem slack_pos (i : ℕ) : 0 < slack i :=
  div_pos (sub_pos.mpr (c_inc i)) (by positivity)

theorem radii {r : ℝ} (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) :
    ∃ R : ℕ → ℝ, (∀ i, 0 < R i) ∧ Tendsto R atTop atTop ∧
      ∀ i, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
        ∀ z : Space d, (∀ x ∈ s, x ∈ ball z (R i)) →
          (s.card : ℝ) ≤ (1+slack i)*vol d (R i) := by
  classical
  choose R hlow h using fun i : ℕ => ((eventually_gt_atTop (i:ℝ)).and
    (finite_window_bound hd hr (show LP d r < 1+slack i by rw [hl]; linarith [slack_pos i]))).exists
  refine ⟨R,fun i => (Nat.cast_nonneg i).trans_lt (hlow i),
    tendsto_atTop_mono (fun i => (hlow i).le) tendsto_natCast_atTop_atTop,?_⟩
  intro i s hs z hz
  let f := fun x : Space d => x-z
  have hi : Function.Injective f := fun _ _ h => sub_left_injective h
  rw [← Finset.card_image_of_injective s hi]
  apply h i
  · intro x hx y hy hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    change r ≤ dist (a-z) (b-z)
    rw [dist_sub_right]
    exact hs ha hb (fun hh => hn (congrArg f hh))
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  simpa [f,mem_ball,← dist_eq_norm] using mem_ball.mp (hz a ha)

def number (s : Finset (Space d)) (R : ℝ) (z : Space d) : ℝ :=
  ∑ x ∈ s, (ball x R).indicator (fun _ => (1:ℝ)) z

theorem number_card (s : Finset (Space d)) (R : ℝ) (z : Space d) :
    ∃ t : Finset (Space d), t ⊆ s ∧ (∀ x ∈ t, x ∈ ball z R) ∧ number s R z = t.card := by
  classical
  refine ⟨s.filter (fun x => z ∈ ball x R),Finset.filter_subset _ _,?_,?_⟩
  · intro x hx
    rw [mem_ball,dist_comm]
    exact (Finset.mem_filter.mp hx).2
  simp [number,Set.indicator]

theorem number_integral {T A R : ℝ} (s : Finset (Space d))
    (hb : ∀ x ∈ s, x ∈ closedBall 0 T) (h : R ≤ A) :
    IntegrableOn (number s R) (ball 0 (T+A)) volume ∧
    (∫ z in ball 0 (T+A), number s R z) = s.card * vol d R := by
  let B := ball (0 : Space d) (T+A)
  let f (x : Space d) := (ball x R).indicator (fun _ => (1:ℝ))
  have hi (x : Space d) (_ : x ∈ s) : IntegrableOn (f x) B volume :=
    (integrableOn_const measure_ball_lt_top.ne).indicator measurableSet_ball
  have he (x : Space d) (hx : x ∈ s) : (∫ z in B, f x z) = vol d R := by
    have hsub : ball x R ⊆ B := ball_subset_ball' (by
      linarith [mem_closedBall.mp (hb x hx)])
    unfold f
    rw [setIntegral_indicator measurableSet_ball,Set.inter_eq_right.mpr hsub,
      setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Measure.addHaar_ball_center]
    rfl
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change (∫ z in B, ∑ x ∈ s, f x z) = _
  rw [integral_finsetSum s hi,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]

def D (s : Finset (Space d)) (R : ℕ → ℝ) (i : ℕ) (z : Space d) : ℝ :=
  ((i:ℝ)+2) * (1+slack i - number s (R i) z / vol d (R i))

theorem vpos {x : ℝ} (hx : 0 < x) : 0 < vol d x :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hx).ne' measure_ball_lt_top.ne

theorem D_integral {T A : ℝ} (s : Finset (Space d)) (R : ℕ → ℝ) (i : ℕ)
    (hb : ∀ x ∈ s, x ∈ closedBall 0 T) (hR : 0 < R i) (h : R i ≤ A)
    (hn : (1-slack i)*vol d (T+A) < s.card) :
    IntegrableOn (D s R i) (ball 0 (T+A)) volume ∧
    (∫ z in ball 0 (T+A), D s R i z) ≤ (c (i+1)-c i)*vol d (T+A) := by
  obtain ⟨hi,he⟩ := number_integral s hb h
  have hc : IntegrableOn (fun _ => 1+slack i) (ball (0 : Space d) (T+A)) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hh := hi.div_const (vol d (R i))
  refine ⟨(hc.sub hh).const_mul _,?_⟩
  unfold D
  rw [integral_const_mul,integral_sub hc hh,integral_div,he,
    mul_div_cancel_right₀ _ (vpos hR).ne',setIntegral_const,smul_eq_mul]
  change ((i:ℝ)+2) * (vol d (T+A) * (1+slack i) - s.card) ≤ _
  have hh' : 2*((i:ℝ)+2)*slack i = c (i+1)-c i := by
    unfold slack
    field_simp
  calc
    _ ≤ ((i:ℝ)+2) * (vol d (T+A)*(1+slack i) - (1-slack i)*vol d (T+A)) := by gcongr
    _ = 2*((i:ℝ)+2)*slack i*vol d (T+A) := by ring
    _ = _ := by rw [hh']

#print axioms radii
#print axioms number_integral
#print axioms D_integral
end Nested
end Sharpness.Packing
