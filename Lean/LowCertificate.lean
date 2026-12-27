import LowLift

/-! Reindexing the signed support to give the precise finite dual program. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Finset
namespace Sharpness.Packing.Li.Pack

variable {n d m q : ℕ} [NeZero n]

theorem certificate (F : Grid n d → ℕ) (s : ℝ)
    (hq : 0 < q) (hqm : q ≤ m^2) (hn : n ≤ m/2+1)
    (hs : 0 ≤ s) (h0 : s * F 0 = (Real.sqrt q/2)^d)
    (hr : ∀ x, x ≠ 0 → F x ≠ 0 → q ≤ ∑ j, (x j).val^2)
    (hu : ∀ k : Fin d → Fin m, 0 ≤ ∑ x, (F x:ℝ) *
      ∏ i, Real.cos (phaseVal m ((k i).val*(x i).val))) :
    Certificate m q (coords F) (weights F s) none := by
  refine ⟨hq,hqm,rfl,h0,?_,?_,?_,fun k => fourier_nonneg F s hs k (hu k)⟩
  · rintro (_|⟨x,u⟩) <;> simp only [weights] <;> positivity
  · rintro (_|⟨x,u⟩) i
    · simp [coords]
    · have h : 2 * (x.val i).val ≤ m := by have := (x.val i).isLt; omega
      cases hi : u i <;> simp [coords,pos,hi] <;> exact_mod_cast h
  · rintro (_|⟨x,u⟩) hx
    · exact False.elim (hx rfl)
    have h : (∑ j, (coords F (some (x,u)) j)^2) = ∑ j, ((x.val j).val:ℤ)^2 := by
      refine sum_congr rfl fun i _ => ?_
      cases hi : u i <;> simp [coords,pos,hi]
    rw [h]
    exact_mod_cast hr x.val x.property.1 x.property.2

theorem reindex {α : Type} [Fintype α] {x : α → Fin d → ℤ} {w : α → ℝ} {a : α} {b : ℝ}
    (h : Certificate m q x w a) (hb : b < (∑ i, w i) / (m:ℝ)^d) :
    Target d m q b := by
  let e := (Fintype.equivFin α).symm
  refine ⟨_,x ∘ e,w ∘ e,e.symm a,?_,by simpa only [Function.comp_apply,e.sum_comp w] using hb⟩
  refine ⟨h.positive,h.size,?_,?_,fun i => h.weights (e i),fun i => h.centered (e i),?_,?_⟩
  · simp only [Function.comp_apply,Equiv.apply_symm_apply,h.origin]
  · simp only [Function.comp_apply,Equiv.apply_symm_apply,h.mass]
  · intro i hi
    exact h.radius (e i) (fun he => hi (e.eq_symm_apply.mpr he))
  · intro k
    simp only [Function.comp_apply]
    rw [e.sum_comp (fun i => w i * Real.cos (angle m k (x i)))]
    exact h.dual k

#print axioms certificate
#print axioms reindex
end Sharpness.Packing.Li.Pack
