import Sharpness.ThetaParity
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Weight-four identification from a theta-series evaluation

The half-period coordinate is exp(π i z). Vanishing of odd coefficients
permits reindexing by the usual period-one q-parameter. Sturm's bound then
identifies any level-one weight-four form with constant one.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Sharpness.ThetaE4
open UpperHalfPlane ModularForm EisensteinSeries PowerSeries Finset ThetaBound
open scoped Real MatrixGroups
local notation "S" => PowerSeries ℝ

theorem weight_four (F : ModularForm 𝒮ℒ 4) (h : (qExpansion 1 F).coeff 0 = 1) :
    F = E₄ := by
  have h₄ : (qExpansion 1 E₄).coeff 0 = 1 :=
    E_qExpansion_coeff_zero (k := 4) (by decide) ⟨2,rfl⟩
  have hz : (qExpansion 1 (F-E₄ : ModularForm 𝒮ℒ 4)).coeff 0 = 0 := by
    rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      map_sub,h,h₄,sub_self]
  apply sub_eq_zero.mp
  apply ModularForm.sturm_bound_levelOne
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz
  have hp := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hz
  norm_num
  exact pos_of_ne_zero hp

theorem weight_four_expansion (F : ModularForm 𝒮ℒ 4)
    (h : (qExpansion 1 F).coeff 0 = 1) :
    qExpansion 1 F = PowerSeries.map Complex.ofRealHom e4 := by
  rw [weight_four F h,e4_map]

variable {U V G : S} {k : ℤ}

def q (z : ℍ) : ℂ := Complex.exp (π * Complex.I * (z:ℂ))

def Expansion (G : S) (z : ℍ) (v : ℂ) : Prop :=
  HasSum (fun j => (G.coeff j:ℂ) * q z ^ j) v

theorem q_sq (z : ℍ) : q z ^ 2 = Function.Periodic.qParam 1 (z:ℂ) := by
  rw [q,Function.Periodic.qParam,← Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

theorem coeff_of_expansion (F : ModularForm 𝒮ℒ k)
    (ho : ∀ i, G.coeff (2*i+1) = 0)
    (hs : ∀ z : ℍ, Expansion G z (F z)) (j : ℕ) :
    (qExpansion 1 F).coeff j = (G.coeff (2*j) : ℂ) := by
  refine (ModularFormClass.qExpansion_coeff_unique
    (c := fun i => (G.coeff (2*i) : ℂ)) (f := F) one_pos one_mem_strictPeriods_SL ?_ j).symm
  intro z
  let f := fun i => (G.coeff i:ℂ) * q z ^ i
  have hi : Function.Injective (fun i : ℕ => 2*i) := by
    intro i j h
    dsimp at h
    omega
  have h₀ : ∀ i, i ∉ Set.range (fun i : ℕ => 2*i) → f i = 0 := by
    intro i hi'
    have he : i = 2*(i/2)+1 := by
      by_contra he
      exact hi' ⟨i/2,by dsimp; omega⟩
    unfold f
    rw [he,ho,Complex.ofReal_zero,zero_mul]
  have ht := (hi.hasSum_iff h₀).mpr (hs z)
  apply ht.congr_fun
  intro i
  simp only [Function.comp_apply,f,pow_mul,q_sq,smul_eq_mul]

theorem even_lift (F : ModularForm 𝒮ℒ 4) (h₀ : G.coeff 0 = 1)
    (ho : ∀ i, G.coeff (2*i+1) = 0)
    (hc : ∀ j, (qExpansion 1 F).coeff j = (G.coeff (2*j):ℂ)) :
    EvenLift G e4 := by
  have hz : (qExpansion 1 F).coeff 0 = 1 := by simp [hc,h₀]
  refine ⟨fun j => ?_,ho⟩
  apply Complex.ofReal_injective
  rw [← hc,weight_four_expansion F hz,PowerSeries.coeff_map]
  rfl

private theorem square_odd (hp : (∀ j, G.coeff (2*j+1) = 0) ∨ (∀ j, G.coeff (2*j) = 0))
    (i : ℕ) : (G^2).coeff (2*i+1) = 0 := by
  rw [sq,coeff_mul]
  refine sum_eq_zero ?_
  rintro ⟨a,b⟩ hab
  have h : a+b = 2*i+1 := mem_antidiagonal.mp hab
  change G.coeff a * G.coeff b = 0
  rcases hp with hl|hl
  · rcases (show a = 2*(a/2)+1 ∨ b = 2*(b/2)+1 by omega) with h'|h'
    · rw [h',hl,zero_mul]
    · rw [h',hl,mul_zero]
  · rcases (show a = 2*(a/2) ∨ b = 2*(b/2) by omega) with h'|h'
    · rw [h',hl,zero_mul]
    · rw [h',hl,mul_zero]

theorem theta_odd (hu : ∀ j, U.coeff (2*j+1) = 0)
    (hv : ∀ j, V.coeff (2*j) = 0) (i : ℕ) :
    (U^2+3*V^2).coeff (2*i+1) = 0 := by
  rw [map_add,coeff_ofNat_mul,square_odd (.inl hu),square_odd (.inr hv),mul_zero,add_zero]

theorem theta_origin (hu : U.coeff 0 = 1) (hv : V.coeff 0 = 0) :
    (U^2+3*V^2).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hu hv ⊢
  simp [hu,hv]

theorem even_lift_of_coeff (F : ModularForm 𝒮ℒ 4)
    (hu : ∀ j, U.coeff (2*j+1) = 0) (hv : ∀ j, V.coeff (2*j) = 0)
    (h₀ : U.coeff 0 = 1)
    (hc : ∀ j, (qExpansion 1 F).coeff j = ((U^2+3*V^2).coeff (2*j) : ℂ)) :
    EvenLift (U^2+3*V^2) e4 :=
  even_lift F (theta_origin h₀ (by simpa using hv 0)) (theta_odd hu hv) hc

theorem even_lift_of_expansion (F : ModularForm 𝒮ℒ 4)
    (hu : ∀ j, U.coeff (2*j+1) = 0) (hv : ∀ j, V.coeff (2*j) = 0)
    (h₀ : U.coeff 0 = 1)
    (hs : ∀ z : ℍ, Expansion (U^2+3*V^2) z (F z)) :
    EvenLift (U^2+3*V^2) e4 :=
  even_lift_of_coeff F hu hv h₀ (coeff_of_expansion F (theta_odd hu hv) hs)

#print axioms weight_four
#print axioms weight_four_expansion
#print axioms coeff_of_expansion
#print axioms even_lift
#print axioms theta_odd
#print axioms theta_origin
#print axioms even_lift_of_coeff
#print axioms even_lift_of_expansion
end Sharpness.ThetaE4
