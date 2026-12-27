import CirTheta

/-! Splitting off the rational part and summing the remaining shifted Gaussians. -/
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

variable [NeZero q]

theorem term_split (hs : Sieve L a x n K) (hR : 0 < R) (hy : y ∈ L)
    (hz : z ∈ L) (β : ℝ) (h : ℤ) :
    term a R (h/(q:ℝ)+β) (x+(y+q • z)) =
      chi h q (Q a (x+y)) * gaussian (param a R β q) (z+part q (x+y)) := by
  have hd : (y+q • z)-y ∈ mult L q := by rw [add_sub_cancel_left]; exact mult_of_mem _ hz
  have ht := hs.mod_delta hy hd
  rw [delta,delta,sub_sub_sub_cancel_right] at ht
  have he : q • (z+part q (x+y)) = x+(y+q • z) := by
    rw [smul_add,nat_part];abel
  rw [term_add,← term_smul _ _ _ hR,he]
  exact congrArg (· * term a R β (x+(y+q • z))) (chi_eq ht h)

theorem theta_split (hs : Sieve (lattice B) a x n K) (hR : 0 < R) (β : ℝ) (h : ℤ) :
    theta (lattice B) a x R (h/(q:ℝ)+β) =
      ∑ u : Residues d q, chi h q (Q a (x+lift B u)) *
        ∑' z : lattice B, gaussian (param a R β q) ((z:Space d)+part q (x+lift B u)) := by
  rw [theta,split_sum (f:=fun z => term a R (h/(q:ℝ)+β) (x+z)) q
    (term_summable hs.form.pos hR x _)]
  refine sum_congr rfl fun u _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun z => term_split hs hR (lift_mem B u) z.property β h

theorem dual_phase (q : ℕ) (ξ x : Space d) :
    phase (-ξ) (part q x) = chi 1 q ⟪ξ,x⟫ := by
  rw [phase,part,inner_neg_left,real_inner_smul_right,chi,wave]
  congr 1
  push_cast
  ring

theorem separated_phase (h : ℤ) (q : ℕ) (x y ξ : Space d) (a : ℝ) :
    chi h q (Q a (x+y)) * phase (-ξ) (part q (x+y)) =
      (chi h q (Q a x) * chi 1 q ⟪ξ,x⟫) * twist a x h q ξ y := by
  rw [dual_phase,show Q a (x+y) = Q a x + delta a x y by rw [delta,add_sub_cancel],
    chi_add,inner_add_right,chi_add,twist]
  ring

#print axioms theta_split
#print axioms separated_phase
end Sharpness.Packing.Periodic.Circle
