import HolIntegrate

/-! Test the separated atom at zero, using a scale independent of the auxiliary narrow bump. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

variable {D W C : ℝ} {m : Space d → Space d}

variable {h : Space d → ℂ} {v ξ : Space d}

variable {g : 𝓢(Space d,ℂ)}

theorem probe_scale (g : 𝓢(Space d,ℂ)) (hr : 0 < r) (ha : 0 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ (X : Set (Space d)), Separated r X → (∀ x ∈ X, a ≤ ‖x‖) →
      ∀ (φ : 𝓢(Space d,ℂ)) (δ : ℝ), Bump φ δ → ‖series X (probe φ g L)‖ ≤ 1/4 := by
  let C := scaleConst r d * 2
  have hc : 0 < C := mul_pos (scaleConst_pos hr d) (by norm_num)
  have hp : 0 < (1/4)/C := by positivity
  obtain ⟨R,hR,h⟩ := rapid_far (ft g) hp
  let L := R/a+1
  have hl : 1 < L := by unfold L;linarith [div_pos hR ha]
  have hv : 0 < L := by linarith
  refine ⟨L,hv,fun X hs hb φ δ hφ => ?_⟩
  have he (x : Space d) (hx : x ∈ X) : ‖probe φ g L x‖ ≤ ((1/4)/C) * wt x := by
    rw [probe,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφ.bound _)).trans ?_
    have hz : ‖L • x‖ = L*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hv.le]
    have h₁ : R < ‖L • x‖ := by
      rw [hz]
      exact ((div_lt_iff₀ ha).mp (lt_add_one (R/a))).trans_le
        (mul_le_mul_of_nonneg_left (hb _ hx) hv.le)
    refine (h _ h₁).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    rw [wt,wt,hz]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (le_mul_of_one_le_left (norm_nonneg _) hl.le) _) _)
  exact (sum_decay hr hs hp.le he).2.trans_eq (div_mul_cancel₀ _ hc.ne')

theorem probe_at_zero (hφ : Bump φ b) (hg : Bump g 1) (hr : 0 < r)
    (hs : Separated r X) (hx : (0:Space d) ∈ X) (L : ℝ) :
    1 + series (X \ {0}) (probe φ g L) = series X (probe φ g L) := by
  have hh : Summable (fun x : X => probe φ g L x) := by
    apply Summable.of_norm
    refine (rapid_summable hr hs (ft φ)).norm.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro x
    rw [probe,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg.bound _)
  have hu := series_cut (s:={0}) hh (by simpa using hx)
  simpa only [sum_singleton,probe,smul_zero,hφ.zero,hg.zero,one_mul,coe_singleton]
    using hu

theorem detect_origin (hr : 0 < r) (hs : Separated r X) (ht : Separated r Y)
    (hh : ∀ L : ℝ, 0 < L → Detects X Y L) (h₀ : 0 ∈ X)
    (ha : 0 < a) (hy : ∀ y ∈ Y, a ≤ ‖y‖) : False := by
  obtain ⟨g,hg⟩ := bump d one_pos
  obtain ⟨L,hl,hL⟩ := probe_scale g hr (lt_min hr ha)
  obtain ⟨δ,φ,hφ,he⟩ := (hh _ hl).probe_eq hr hs ht hl hg
  have h₁ := hL Y ht (fun y h => (min_le_right _ _).trans (hy y h)) φ δ hφ
  have h₂ := hL (X \ {0}) (sub_sep hs Set.sdiff_subset) (by
    intro x hx
    rw [← dist_zero_right]
    exact (min_le_left _ _).trans (hs hx.1 h₀ hx.2)) φ δ hφ
  have h₃ : (1:ℂ) = series Y (probe φ g L) - series (X \ {0}) (probe φ g L) :=
    eq_sub_of_add_eq ((probe_at_zero hφ hg hr hs h₀ _).trans he)
  have h₄ := (congrArg norm h₃).le.trans (norm_sub_le _ _)
  rw [norm_one] at h₄
  linarith

#print axioms detect_origin
end Boundary
end Sharpness.Packing.Horizon
