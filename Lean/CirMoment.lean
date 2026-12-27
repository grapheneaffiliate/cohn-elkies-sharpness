import CirOrthogonal
import CirDominance

/-! Absolute termwise integration of the Gaussian series and the surviving shell. -/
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

def atom (a R t : ℝ) (x : Space d) (u : ℝ) := wave (u * -t) * term a R (u/R^2) x

theorem atom_series [DiscreteTopology L] [IsZLattice ℝ L] (ha : 0 < a) (hR : 0 < R) (x : Space d) (t : ℝ) :
    HasSum (fun v : L => ∫ u in domain R, atom a R t (x+(v:Space d)) u)
      (∫ u in domain R, wave (u * -t) * theta L a x R (u/R^2)) := by
  have hi (y : L) : IntegrableOn (atom a R t (x+(y:Space d))) (domain R) := by
    exact ((wave_scale t).mul ((term_cont a R _).comp (continuous_id.div_const _))).integrableOn_Icc
  have hn : Summable (fun v : L => ∫ u in domain R, ‖atom a R t (x+(v:Space d)) u‖) := by
    refine ((term_summable (L:=L) ha hR x 0).norm.mul_left (R^2)).congr fun y => ?_
    simp only [atom,norm_mul,wave_norm,one_mul,term_norm,setIntegral_const,domain_measure,
      smul_eq_mul]
  have hh := hasSum_integral_of_summable_integral_norm hi hn
  simpa only [theta,atom,← tsum_mul_left] using hh

theorem atom_integral (hR : 0 < R) (ht : ∃ i : ℤ, Q a x - R^2*t = i) :
    (∫ u in domain R, atom a R t x u) =
      if Q a x = R^2*t then ((Real.exp (-t) * R^2 : ℝ):ℂ) else 0 := by
  let c := Q a x/R^2 - t
  have he : R^2*c = Q a x - R^2*t := by
    rw [show c = Q a x/R^2-t by rfl,mul_sub,mul_div_cancel₀ _ (by positivity)]
  have hc : c = 0 ↔ Q a x = R^2*t := by
    rw [← sub_eq_zero (a:=Q a x),← he,mul_eq_zero,or_iff_right (by positivity : R^2 ≠ 0)]
  have hv : atom a R t x = fun u => (Real.exp (-(Q a x/R^2)) : ℂ) * wave (u*c) := by
    funext u
    rw [atom,term,mul_left_comm,← wave_add,show u * -t + u/R^2 * Q a x = u*c by
      dsimp only [c];ring]
  rw [hv,integral_const_mul,wave_integral (show ∃ i : ℤ, R^2*c = i by rwa [he])]
  simp only [hc]
  split_ifs with h
  · rw [h,mul_div_cancel_left₀ _ (by positivity),Complex.ofReal_mul]
  rw [mul_zero]

theorem moment_series (hs : Sieve (lattice B) a x n K)
    (hR : 0 < R) (ht : ∃ i : ℤ, R^2*t - Q a x = i) :
    HasSum (fun v : lattice B =>
      if Q a (x+(v:Space d)) = R^2*t then ZLattice.covolume (lattice B) volume *
          (Real.exp (-t) * R^2) else 0) (moment B a x R t).re := by
  let V := ZLattice.covolume (lattice B) volume
  have he : moment B a x R t = (V:ℂ) *
      (∫ u in domain R, wave (u * -t) * theta (lattice B) a x R (u/R^2)) := by
    unfold moment mass
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => mul_left_comm _ _ _
  rw [he]
  have h := Complex.reCLM.hasSum ((atom_series (L:=lattice B) hs.form.pos hR x t).mul_left (V:ℂ))
  refine h.congr_fun (fun v => ?_)
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hs.integral v.property
  unfold delta at hj
  have hz : ∃ j : ℤ, Q a (x+(v:Space d)) - R^2*t = j := ⟨j-i,by rw [Int.cast_sub];linarith⟩
  rw [atom_integral hR hz]
  split_ifs
  · rw [← Complex.ofReal_mul]; rfl
  simp

#print axioms atom_series
#print axioms atom_integral
#print axioms moment_series
end Sharpness.Packing.Periodic.Circle
