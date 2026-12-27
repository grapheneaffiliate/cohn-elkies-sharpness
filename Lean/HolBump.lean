import HolHigh

/-! A normalized compact frequency bump of any prescribed radius. -/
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

structure Bump (φ : 𝓢(Space d,ℂ)) (r : ℝ) : Prop where
  supp : tsupport φ ⊆ closedBall 0 r
  zero : ft φ 0 = 1
  bound : ∀ x, ‖ft φ x‖ ≤ 1

theorem Bump.compact (hb : Bump φ r) : HasCompactSupport φ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hb.supp

theorem Bump.norm (hb : Bump φ r) (hx : φ x ≠ 0) : ‖x‖ ≤ r := by
  rw [← dist_zero_right]
  exact mem_closedBall.mp (hb.supp (subset_closure (s:=Function.support φ) hx))

theorem bump (d : ℕ) (hr : 0 < r) : ∃ φ : 𝓢(Space d,ℂ), Bump φ r := by
  obtain ⟨g,_,hi,hg,h₀,hz⟩ := HalfMass.bump_exists (Space d) hr
  have hint := g.integrable (μ:=volume)
  have hpos : 0 < ∫ x, (g x).re := integral_pos_of_integrable_nonneg_ne_zero
    (x:=0) (Complex.continuous_re.comp g.continuous) hint.re hg (by simp [h₀])
  have hre : (∫ x, (g x).re) = (ft g 0).re := Eq.trans (show (∫ x, (g x).re) = (∫ x, g x).re from integral_re hint)
      (congrArg Complex.re (HalfMass.integral_at_zero g))
  have hne : ft g 0 ≠ 0 := by intro h;rw [hre,h,Complex.zero_re] at hpos;exact hpos.false
  have hn : (∫ x, ‖g x‖) ≤ ‖ft g 0‖ := by
    have he : (fun x => ‖g x‖) = fun x => (g x).re := by
      funext x
      have hu : ((g x).re:ℂ) = g x := by apply Complex.ext <;> simp [hi]
      exact (congrArg (fun z : ℂ => ‖z‖) hu.symm).trans
        ((Complex.norm_real _).trans (Real.norm_of_nonneg (hg x)))
    rw [he,hre]
    exact Complex.re_le_norm _
  let φ := (ft g 0)⁻¹ • g
  have he (x : Space d) : ft φ x = (ft g 0)⁻¹ * ft g x := by
    rw [show φ=(ft g 0)⁻¹ • g by rfl,ft,FourierTransform.fourier_smul]
    rfl
  refine ⟨φ,?_,(he 0).trans (inv_mul_cancel₀ hne),fun x => ?_⟩
  · refine closure_minimal (fun x hx => mem_closedBall.mpr ?_) isClosed_closedBall
    rw [dist_zero_right]
    refine le_of_not_ge fun h => hx ?_
    simp [φ,hz x h]
  rw [he,norm_mul,norm_inv,inv_mul_eq_div,div_le_one (norm_pos_iff.mpr hne)]
  have ht := Real.norm_fourier_le_integral_norm (g:Space d → ℂ) x
  rw [← SchwartzMap.fourier_coe] at ht
  exact ht.trans hn

#print axioms bump
end Boundary
end Sharpness.Packing.Horizon
