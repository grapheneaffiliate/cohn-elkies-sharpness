import CirDomain

/-! A uniform integral comparison for the real part of the projected coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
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

def moment (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d) (R t : ℝ) :=
  ∫ u in domain R, wave (u * -t) * mass B a x R (u/R^2)

def windowed (d : ℕ) (R t : ℝ) := ∫ u in domain R, wave (u * -t) * kernel d u

theorem moment_bound (hd : 5 ≤ d) (hs : Sieve (lattice B) a x n K)
    (hm : Clears n m) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R →
      factor d a * R^d * (windowed d R t).re - (moment B a x R t).re ≤
        R^2 * (C * R^nu d) + factor d a * R^d * (∫ u in domain R, arcs d R m u) := by
  obtain ⟨C,hC,h⟩ := scaled hd hs hm
  refine ⟨C,hC,fun R h4 => ?_⟩
  have hR : 0 < R := by linarith
  let D := factor d a * R^d
  let F (u : ℝ) := wave (u * -t) * mass B a x R (u/R^2)
  let G (u : ℝ) := (D:ℂ) * (wave (u * -t) * kernel d u)
  have hi : IntegrableOn F (domain R) := ((wave_scale t).mul
    ((mass_cont B hs.form.pos x hR).comp (continuous_id.div_const _))).integrableOn_Icc
  have hj : IntegrableOn G (domain R) :=
    ((projected_int hd t).const_mul (D:ℂ)).integrableOn
  have hl : IntegrableOn (fun _ : ℝ => C * R^nu d) (domain R) :=
    continuous_const.integrableOn_Icc
  have hm' : IntegrableOn (fun u => D * arcs d R m u) (domain R) :=
    ((arcs_int hd R m).const_mul D).integrableOn
  have he : (∫ u in domain R, F u - G u) =
      moment B a x R t - (D:ℂ) * windowed d R t := by
    rw [integral_sub hi hj]
    unfold G
    rw [integral_const_mul]
    rfl
  have hp := (norm_integral_le_integral_norm (μ:=volume.restrict (domain R))
    (fun u => F u - G u)).trans
      (setIntegral_mono_on (hi.sub hj).norm (hl.add hm') measurableSet_Icc
        (fun u hu => show ‖F u-G u‖ ≤ C * R^nu d + D * arcs d R m u from by
          unfold F G
          rw [mul_left_comm (D:ℂ),← mul_sub,norm_mul,wave_norm,one_mul]
          exact h R h4 u hu))
  change ‖∫ u in domain R, F u-G u‖ ≤
    ∫ u in domain R, C * R^nu d + D * arcs d R m u at hp
  rw [he,integral_add hl hm',setIntegral_const,integral_const_mul,
    domain_measure,smul_eq_mul] at hp
  refine le_trans ?_ hp
  rw [norm_sub_rev]
  convert Complex.re_le_norm ((D:ℂ) * windowed d R t - moment B a x R t) using 1
  simp only [D,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

#print axioms moment_bound
end Sharpness.Packing.Periodic.Circle
