import SosGauss

/-! The Fourier intertwining law for radial differentiation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

def axis (m : Space d) (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) (∂_{m} f)

theorem axis_apply (m x : Space d) (f : 𝓢(Space d, ℂ)) :
    axis m f x = ⟪x,m⟫ • fderiv ℝ f x m := by
  have ht : (inner ℝ · m).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [axis,smulLeftCLM_apply_apply ht,lineDerivOp_apply,
    ((f.hasFDerivAt x).hasLineDerivAt m).lineDeriv]

theorem axis_fourier (m x : Space d) (hm : ‖m‖ = 1) (f : 𝓢(Space d, ℂ)) :
    𝓕 (axis m f) x = -(axis m (𝓕 f) x + 𝓕 f x) := by
  let c : ℂ := 2 * π * Complex.I
  have hc : c ≠ 0 := by unfold c; exact mul_ne_zero (by norm_cast;positivity) Complex.I_ne_zero
  let u := (innerSL ℝ).flip m
  have ht : (inner ℝ · m).HasTemperateGrowth := u.hasTemperateGrowth
  have he : ⇑(𝓕 (∂_{m} f) : 𝓢(Space d, ℂ)) = c • (⇑u • ⇑(𝓕 f : 𝓢(Space d, ℂ))) := by
    rw [fourier_lineDerivOp_eq]
    funext y
    rw [smul_apply,smulLeftCLM_apply_apply ht]
    rfl
  have hh := ((u.hasFDerivAt.smul ((𝓕 f : 𝓢(Space d, ℂ)).hasFDerivAt x)).const_smul c).hasLineDerivAt m
  have h := DFunLike.congr_fun (lineDerivOp_fourier_eq (∂_{m} f) m) x
  rw [lineDerivOp_apply,he,hh.lineDeriv,fourier_smul,smul_apply] at h
  have ht' : u m = 1 := by
    change ⟪m,m⟫ = 1
    rw [real_inner_self_eq_norm_sq,hm,one_pow]
  change c • (u x • fderiv ℝ (𝓕 f : 𝓢(Space d,ℂ)) x m + u m • 𝓕 f x) =
    (-c) • 𝓕 (axis m f) x at h
  rw [ht',one_smul] at h
  rw [neg_smul,← smul_neg] at h
  have heq := smul_right_injective ℂ hc h
  rw [axis_apply]
  have hh' := congrArg (fun z : ℂ => -z) heq
  simp only [neg_neg] at hh'
  exact hh'.symm

def basis (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
def euler (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) := ∑ i, axis (basis d i) f

theorem euler_apply (f : 𝓢(Space d, ℂ)) (x : Space d) :
    euler f x = fderiv ℝ f x x := by
  have hx := (basis d).sum_repr x
  rw [euler,_root_.sum_apply]
  have hv := congrArg (fderiv ℝ f x) hx
  rw [map_sum] at hv
  rw [← hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [axis_apply,map_smul,OrthonormalBasis.repr_apply_apply,real_inner_comm]

theorem euler_fourier (f : 𝓢(Space d, ℂ)) (x : Space d) :
    𝓕 (euler f) x = -(euler (𝓕 f) x + (d:ℂ)*𝓕 f x) := by
  rw [euler,fourier_sum,_root_.sum_apply,euler,_root_.sum_apply]
  simp_rw [axis_fourier _ _ ((basis d).norm_eq_one _)]
  simp [Finset.sum_neg_distrib,Finset.sum_add_distrib]

#print axioms axis_fourier
#print axioms euler_apply
#print axioms euler_fourier
end Sharpness.Packing.CdLS
