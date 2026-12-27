import HorSeries

/-! Decay of a Schwartz test and its derivatives, uniform over all separated configurations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

variable {φ : 𝓢(Space d,ℂ)}

theorem rapid_all (φ : 𝓢(Space d,ℂ)) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, (1+‖x‖)^k * ‖iteratedFDeriv ℝ n φ x‖ ≤ C := by
  let m := (k,n)
  let K := 2 ^ k * ((Finset.Iic m).sup (fun j => SchwartzMap.seminorm ℝ j.1 j.2)) φ
  have h (x : Space d) : (1+‖x‖)^k * ‖iteratedFDeriv ℝ n φ x‖ ≤ K :=
    SchwartzMap.one_add_le_sup_seminorm_apply (m:=m) (𝕜:=ℝ) le_rfl le_rfl φ x
  have hK : 0 ≤ K := le_trans (by positivity) (h 0)
  exact ⟨K+1,by positivity,fun x => (h x).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem rapid (φ : 𝓢(Space d,ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, (1+‖x‖)^k * ‖φ x‖ ≤ C := by
  simpa using rapid_all φ k 0

theorem rapid_wt (φ : 𝓢(Space d,ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖φ x‖ ≤ C*wt x := by
  obtain ⟨C,hC,h⟩ := rapid φ (d+2)
  refine ⟨C,hC,fun x => ?_⟩
  rw [wt,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact h x

theorem rapid_summable (hr : 0 < r) (hs : Separated r X) (φ : 𝓢(Space d,ℂ)) :
    Summable (fun x : X => φ x) := by
  obtain ⟨C,hC,h⟩ := rapid_wt φ
  exact (sum_decay (f:=φ) hr hs hC.le fun x _ => h x).1

theorem rapid_far (φ : 𝓢(Space d,ℂ)) (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space d, R < ‖x‖ → ‖φ x‖ ≤ a*wt x := by
  obtain ⟨C,hC,h⟩ := rapid φ (d+2+1)
  refine ⟨C/a,by positivity,fun x hx => ?_⟩
  rw [wt,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+‖x‖)
  have hv := h x
  rw [pow_succ] at hv
  linarith only [hv,ha,(div_lt_iff₀ ha).mp hx]

theorem small_tail (hr : 0 < r) (φ : 𝓢(Space d,ℂ)) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ X : Set (Space d), Separated r X → ∀ s : Finset (Space d),
      (s:Set _) ⊆ X → (∀ x ∈ X, dist x 0 ≤ R → x ∈ s) →
      dist (series X φ) (∑ x ∈ s, φ x) ≤ ε := by
  have hc := scaleConst_pos hr d
  obtain ⟨R,hR,h⟩ := rapid_far φ (div_pos he (by positivity : 0 < scaleConst r d * 2))
  refine ⟨R,hR,fun X hs s ht hv => ?_⟩
  rw [← series_cut (rapid_summable hr hs φ) ht,dist_eq_norm,add_sub_cancel_left]
  have hs' : Separated r (X \ s) := fun _ hx _ hy => hs hx.1 hy.1
  refine (sum_decay (f:=φ) hr hs' (by positivity : 0 ≤ ε/(scaleConst r d * 2))
    (fun x hx => h x ?_)).2.trans_eq (div_mul_cancel₀ _ (by positivity))
  exact lt_of_not_ge fun h' => hx.2 (hv x hx.1 (by rwa [dist_zero_right]))

#print axioms rapid_summable
#print axioms small_tail
end Sharpness.Packing.Horizon
