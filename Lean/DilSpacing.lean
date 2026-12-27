import DilBudgets

/-! Selecting a common sequence of radii and finite disjoint sets of witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}

variable {ρ : ℕ → ℝ} {A : ℝ}

structure Spacing (ρ : ℕ → ℝ) (A : ℝ) : Prop where
  step : 0 < A
  pos : ∀ i, 1 ≤ ρ i
  wide : ∀ i, 4*A ≤ (ρ i)^2
  next : ∀ i, (ρ (i+1))^2 = (ρ i)^2 + A

theorem Spacing.positive (h : Spacing ρ A) (i : ℕ) : 0 < ρ i :=
  one_pos.trans_le (h.pos i)

theorem Spacing.strict (h : Spacing ρ A) : StrictMono ρ := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  nlinarith [h.step,h.next i,h.positive (i+1),h.positive i]

theorem Spacing.grows (h : Spacing ρ A) : Tendsto ρ atTop atTop := by
  have he (i : ℕ) : (ρ i)^2 = (ρ 0)^2 + i*A := by
    induction i with
    | zero => simp
    | succ i ih => rw [h.next i,ih,Nat.cast_succ];ring
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨j,hj⟩ := exists_nat_gt (b^2/A)
  filter_upwards [eventually_ge_atTop j] with i hi
  refine le_trans ?_ (h.strict.monotone hi)
  nlinarith [(div_lt_iff₀ h.step).mp hj,he j,h.positive j,sq_nonneg (ρ 0)]

theorem Spacing.le_two (h : Spacing ρ A) (i : ℕ) : ρ (i+1) ≤ 2*ρ i := by
  nlinarith [h.next i,h.wide i,h.positive i,sq_nonneg (ρ i)]

theorem square_ρ (ha : 0 < a) (hr : 0 ≤ r) :
    (Real.sqrt (r/(a/2)))^2 = r/(a/2) := Real.sq_sqrt (by positivity)

theorem radii (hs : Supply Y) (hH : 0 < H) :
    ∃ (ρ : ℕ → ℝ) (A c : ℝ) (t : ℕ → Finset (Space d)), Spacing ρ A ∧ 0 < c ∧
      ∀ i, (∀ x ∈ t i, x ∈ Y ∧ H < ‖x‖ ∧ ‖x‖ = ρ i) ∧
        c * ρ i ^ (d-2) ≤ (t i).card := by
  obtain ⟨a,c,v,k,ha,hc,hk,h⟩ := hs
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  let A := (k:ℝ)/(a/2)
  have hA : 0 < A := by unfold A;positivity
  have ha' : 0 < a/2 := by positivity
  obtain ⟨z,hz,hz'⟩ := above_mod hk v (max b ((4*A+H^2+1)*(a/2)))
  let r (i : ℕ) := z+k*i
  let ρ (i : ℕ) := Real.sqrt (r i/(a/2))
  have hz₀ : 4*A+H^2+1 < z/(a/2) := (lt_div_iff₀ ha').mpr ((le_max_right _ _).trans_lt hz)
  have hz₁ : 0 < z := (show 0 < (4*A+H^2+1)*(a/2) by positivity).trans_le
    ((le_max_right _ _).trans hz.le)
  have hp (i) : 0 < r i := by unfold r;positivity
  have hρ (i) : (ρ i)^2 = r i/(a/2) := square_ρ ha (hp i).le
  have hw (i) : 4*A+H^2+1 < (ρ i)^2 := by
    rw [hρ]
    exact hz₀.trans_le (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) ha'.le)
  have hl (i) : 0 < ρ i := Real.sqrt_pos.mpr (div_pos (hp i) ha')
  have h₁ : Spacing ρ A := by
    refine ⟨hA,fun i => ?_,fun i => ?_,fun i => ?_⟩
    · nlinarith [hl i,hw i,sq_nonneg H]
    · linarith [hw i,sq_nonneg H]
    rw [hρ,hρ]
    unfold A r
    rw [Nat.cast_succ];ring
  have h₂ (i) : Plentiful Y a (r i) c := by
    refine hb _ (((le_max_left _ _).trans hz.le).trans (le_add_of_nonneg_right
      (by positivity))) ?_
    rw [show r i-v = z-v+k*i by unfold r;ring]
    exact hz'.add ⟨i,by rw [Int.cast_natCast]⟩
  unfold Plentiful at h₂
  choose t ht hw' using h₂
  refine ⟨ρ,A,c*countWeight d (a/2),t,h₁,mul_pos hc (countWeight_pos _ ha'),fun i => ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨hx',hq⟩ := ht i _ hx
    have hn : ‖x‖ = ρ i := by
      unfold Q at hq
      have he : ‖x‖^2 = (ρ i)^2 := by rw [hρ,eq_div_iff ha'.ne',mul_comm,hq]
      nlinarith [norm_nonneg x,hl i]
    exact ⟨hx',by rw [hn];nlinarith [hw i,hl i],hn⟩
  change c * countWeight d (a/2) * countWeight d (r i/(a/2)) ≤ _
  rw [countWeight_div d (hp i).le,mul_assoc,mul_div_cancel₀ _ (countWeight_pos d ha').ne']
  exact hw' i

#print axioms Spacing.strict
#print axioms Spacing.grows
#print axioms radii
end Sharpness.Packing.Periodic.Dilation
