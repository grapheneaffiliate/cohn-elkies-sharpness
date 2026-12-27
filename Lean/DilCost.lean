import DilSymmetric
import DilDiagonal

/-! Charge arbitrary finite unweighted sums to one finite core remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}

def cost (s t : Finset (Space d)) (f : Space d → ℂ) (u : ℝ) :=
  atScale s t f u - (s.card:ℝ) * (u^d)⁻¹

theorem signs (hf : IntegrableOptimizer r f) (hx : r ≤ ‖x‖) : (f x).re = -‖f x‖ := by
  have h : ((f x).re : ℂ) = f x := Complex.ext rfl (hf.real _).symm
  have hh := congrArg norm h.symm
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (hf.tail _ hx)] at hh
  rw [hh,neg_neg]

theorem signs_hat (hf : IntegrableOptimizer r f) (x : Space d) :
    (𝓕 f x).re = ‖𝓕 f x‖ := by
  have h : ((𝓕 f x).re : ℂ) = 𝓕 f x := Complex.ext rfl (hf.realHat _).symm
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf.nonneg x)] using congrArg norm h

theorem cost_lower [DiscreteTopology J] [IsZLattice ℝ J] (h : Reps J X s)
    (h₀ : 0 ∈ X) (hw : Witness P f X) (ha : DualApprox P.r f)
    (hv : Core J s t P.r H) (hS : ∀ x ∈ S, x ∈ J ∧ H < ‖x‖)
    (hk : ∀ w ∈ K, w ∈ dual (hullZ X) ∧ w ≠ 0) (hu : 1/2 ≤ u) :
    (s.card:ℝ) * ((∑ x ∈ S, ‖f (u • x)‖) + (u^d)⁻¹ * (∑ w ∈ K, ‖𝓕 f (u⁻¹ • w)‖)) ≤
      cost s t f u := by
  classical
  have ht : ∀ x ∈ t ∪ S, x ∈ J := fun x hx =>
    (mem_union.mp hx).elim (hv.sub x) (fun hh => (hS x hh).1)
  have ht' : ∀ w ∈ insert 0 K, w ∈ dual (hullZ X) := by
    intro w he
    rcases mem_insert.mp he with rfl|hw'
    · exact Submodule.zero_mem _
    exact (hk w hw').1
  have he := crop_limit h h₀ (intensity h hw) ht ht' (by linarith : 0 < u) ha
    (fun i x hx hn => hv.scale hu i hx (fun hxt => hn (mem_union_left _ hxt)))
  have hK : (0:Space d) ∉ K := fun hh => (hk 0 hh).2 rfl
  have he' : samples s (t ∪ S) (fun x => f (u • x)) =
      atScale s t f u + samples s S (fun x => f (u • x)) := by
    unfold atScale samples
    simp_rw [sum_union (hv.disjoint (fun x hx => (hS x hx).2)),sum_add_distrib]
  rw [he',sum_insert hK,smul_zero,hw.opt.originHat,Complex.one_re,mul_one,← mul_sum] at he
  simp only [signs_hat hw.opt] at he
  have hs := far_bound hv hS hw.opt hu
  have hh (x) (hx : x ∈ S) : (f (u • x)).re = -‖f (u • x)‖ := by
    obtain ⟨p,hp⟩ := h.nonempty h₀
    have ht₀ := hv.scale hu (⟨p,hp⟩,⟨p,hp⟩) (hS _ hx).1
      (fun hxt => (hS x hx).2.not_ge (hv.radius x hxt))
    exact signs hw.opt (by simpa [diff] using ht₀)
  rw [sum_congr rfl hh,sum_neg_distrib] at hs
  unfold cost
  linarith only [hs,he]

#print axioms signs
#print axioms signs_hat
#print axioms cost_lower
end Sharpness.Packing.Periodic.Dilation
