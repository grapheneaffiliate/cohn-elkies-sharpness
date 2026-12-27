import CirKernel

/-! A positive-frequency bump and a product-integrability lemma for the profile. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

theorem bump_pos :
    ∃ φ : 𝓢(ℝ,ℂ), (∀ t, (φ t).im = 0) ∧ (∀ t, 0 ≤ (φ t).re) ∧
      φ 1 = 1 ∧ ∀ t, t ≤ 0 → φ t = 0 := by
  obtain ⟨u,_,hi,hp,hu,hz⟩ := HalfMass.bump_exists ℝ (by norm_num : 0 < (1:ℝ)/2)
  let v (t : ℝ) := u (t-1)
  have hc : HasCompactSupport v := by
    apply HasCompactSupport.intro (isCompact_closedBall (1:ℝ) (1/2))
    intro x hx
    exact hz _ (by rw [← dist_eq_norm];exact le_of_not_ge hx)
  have hd : ContDiff ℝ (↑(⊤:ℕ∞)) v := (u.smooth _).comp (contDiff_id.sub contDiff_const)
  refine ⟨hc.toSchwartzMap hd,fun t => hi _,fun t => hp _,?_,?_⟩
  · change u (1-1) = 1
    rwa [sub_self]
  intro t ht
  exact hz _ (by rw [Real.norm_eq_abs,abs_of_nonpos (by linarith : t-1 ≤ 0)];linarith)

theorem wave_cont : Continuous wave := by
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem product_int {V : Type*} [TopologicalSpace V] [MeasureSpace V]
    [BorelSpace V] [SecondCountableTopology V]
    {F : V → ℂ} {z : V → ℝ} {g : ℝ → ℂ}
    (hf : Integrable F) (hc : Continuous F) (hz : Continuous z)
    (hg : Integrable g) (hd : Continuous g) :
    Integrable (Function.uncurry fun x t => F x * wave (t*z x) * g t)
      (volume.prod volume) := by
  apply (hf.norm.mul_prod hg.norm).mono'
  · apply Continuous.aestronglyMeasurable
    exact ((hc.comp continuous_fst).mul
      (wave_cont.comp (continuous_snd.mul (hz.comp continuous_fst)))).mul (hd.comp continuous_snd)
  exact Eventually.of_forall fun p => by simp only [Function.uncurry,norm_mul,wave_norm,mul_one,
    le_refl]

theorem inv_bump (φ : 𝓢(ℝ,ℂ)) (x : ℝ) :
    (∫ t, wave (t*x) * (𝓕 φ) t) = φ x := by
  have h : (𝓕⁻ (𝓕 φ)) x = φ x := congrArg (fun g : 𝓢(ℝ,ℂ) => g x)
    (FourierPair.fourierInv_fourier_eq φ)
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq'] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [wave,Real.inner_apply,smul_eq_mul]
  push_cast
  congr 2
  ring

#print axioms bump_pos
#print axioms product_int
#print axioms inv_bump
end Sharpness.Packing.Periodic.Circle
