import DilNear

/-! Only diagonal pairs contribute at scale one. Far diagonal pairs carry a full unweighted copy. -/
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

theorem diag_sum (s : Finset (Space d)) (F : s × s → ℝ) (a : ℝ)
    (he : ∀ i : s × s, i.1 = i.2 → F i = a) (hn : ∀ i : s × s, i.1 ≠ i.2 → F i ≤ 0) :
    ∑ i, F i ≤ (s.card:ℝ)*a := by
  classical
  have h (i : s × s) : F i ≤ if i.1 = i.2 then a else 0 := by
    split_ifs with h
    · exact (he _ h).le
    exact hn _ h
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  simp [Fintype.sum_prod_type]

theorem origin_bound (hv : Core J s t r H) (h : Reps J X s) (hw : Witness P f X) :
    samples s t f ≤ s.card := by
  have h₁ (i : s × s) (x : Space d) (hx : x ∈ t) (hn : i.1 ≠ i.2 ∨ x ≠ 0) :
      f (x+diff i) = 0 := by
    have h' := h.mem i.1.property (hv.sub _ hx)
    rw [diff,← add_sub_assoc]
    refine hw.zeros h' (h.sub i.2.property) ?_
    intro he
    have hv' := h.distinct _ i.2.property _ i.1.property
      (by rw [← he,add_sub_cancel_right];exact hv.sub x hx)
    have he' : i.1 = i.2 := Subtype.ext hv'.symm
    rw [hv'.symm] at he
    exact hn.elim (fun e => e he') (fun e => e (add_right_cancel (he.trans (zero_add _).symm)))
  rw [samples,← mul_one (s.card:ℝ)]
  refine diag_sum s _ _ (fun i hi => ?_) (fun i hi => ?_)
  · rw [sum_eq_single_of_mem 0 hv.zero (fun y hy hn => by rw [h₁ i y hy (.inr hn),Complex.zero_re])]
    simp [diff,hi,hw.opt.origin]
  exact sum_nonpos fun x hx => le_of_eq (by rw [h₁ i x hx (.inl hi),Complex.zero_re])

theorem far_bound (hv : Core J s t r H) (hS : ∀ x ∈ S, x ∈ J ∧ H < ‖x‖)
    (hf : IntegrableOptimizer r f) (hu : 1/2 ≤ u) :
    samples s S (fun x => f (u • x)) ≤
      (s.card:ℝ) * ∑ x ∈ S, (f (u • x)).re := by
  unfold samples
  refine diag_sum s _ _ (fun i hi => ?_) (fun i _ => ?_)
  · simp [diff,hi]
  refine sum_nonpos fun x hx => hf.tail _ (hv.scale hu i (hS x hx).1 (fun hn =>
    (hS x hx).2.not_ge (hv.radius x hn)))

#print axioms diag_sum
#print axioms origin_bound
#print axioms far_bound
end Sharpness.Packing.Periodic.Dilation
