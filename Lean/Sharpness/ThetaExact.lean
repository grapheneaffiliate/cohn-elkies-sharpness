import Sharpness.ThetaAnalytic
import Sharpness.ThetaGaussian
import Sharpness.ThetaCountsLaw

/-! The two concrete factors, their inversion and the exact E₄ identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open UpperHalfPlane
open scoped MatrixGroups Real
namespace Sharpness.ThetaFour
open Packing.Asym ThetaGaussian

theorem term_nome (b : Bool) (x : Z4) (z : ℂ) :
    term b z x = nome z ^ blockWeight b x := by
  rw [term,nome,← Complex.exp_natCast_mul]
  congr 1
  ring

theorem expand_B : Expansion (U-V) B := by
  intro z hz
  apply eval_group (blockWeight false) (blockSign true) _ block_signed
  exact (B_summable hz).hasSum.congr_fun fun x => by rw [term_nome]

theorem expand_C : Expansion (2*V) C := by
  intro z hz
  apply eval_group (blockWeight true) (fun _ => 1) _ block_half
  exact (C_summable hz).hasSum.congr_fun fun x => by rw [term_nome,Complex.ofReal_one,one_mul]

theorem invert_B {z : ℂ} (hz : 0 < z.im) :
    B (-1/z) = -z^2 * C z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have hp : 0 < (-1/z).im := by
    rw [Complex.div_im]
    simpa [neg_div] using div_pos hz (Complex.normSq_pos.mpr hn)
  have h := C_inv hp
  rw [show -1 / (-1/z) = z by field_simp] at h
  rw [h]
  field_simp

theorem modular_series {n : ℕ} (w : ℕ → ℝ) (hs : ∀ i ≤ 2*n, w (2*n-i) = w i)
    (ho : ∀ j : ℕ, (homogeneous (2*n) w (U-V) (2*V)).coeff (2*j+1) = 0) :
    ∃ G : ModularForm 𝒮ℒ (↑(2*(2*n):ℕ)),
      ∀ j : ℕ, (qExpansion 1 G).coeff j =
        ((homogeneous (2*n) w (U-V) (2*V)).coeff (2*j) : ℂ) :=
  modular_poly w expand_B expand_C (fun _ => invert_B) (fun _ => C_inv) hs ho

theorem quadratic : homogeneous 2 (fun _ => 1) (U-V) (2*V) = U^2+3*V^2 := by
  norm_num [homogeneous,Finset.sum_range_succ]
  ring

theorem e4_identity : ThetaBound.EvenLift (U^2+3*V^2) ThetaBound.e4 := by
  have ho := ThetaE4.theta_odd U_odd V_even
  obtain ⟨G,hG⟩ := modular_series (n:=1) (fun _ => 1) (by intros; rfl) (by
    change ∀ j, (homogeneous 2 (fun _ => 1) (U-V) (2*V)).coeff (2*j+1) = 0
    rwa [quadratic])
  apply ThetaE4.even_lift_of_coeff G U_odd V_even U_zero
  intro j
  rw [hG]
  change ((homogeneous 2 (fun _ => 1) (U-V) (2*V)).coeff (2*j) : ℂ) = _
  rw [quadratic]

#print axioms term_nome
#print axioms expand_B
#print axioms expand_C
#print axioms invert_B
#print axioms modular_series
#print axioms quadratic
#print axioms e4_identity
end Sharpness.ThetaFour
