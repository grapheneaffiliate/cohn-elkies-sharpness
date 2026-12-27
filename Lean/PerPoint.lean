import PerTone

/-! Sampling a separated lattice with a translated test function. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}

open Classical in
def bit (X : Set (Space d)) (x : Space d) : ℝ := if x ∈ X then 1 else 0

theorem bit_ne : bit X x ≠ 0 ↔ x ∈ X := by
  classical
  simp [bit]

theorem Reps.sample_bit (h : Reps L X s) {φ : 𝓢(Space d,ℂ)} (hp : φ 0 = 1)
    (hz : ∀ y ∈ X, y ≠ x → φ (y-x) = 0) :
    sample L s φ (-x) = bit X x := by
  classical
  have hphi (u : Space d) (hu : u ∈ s) (i : L) (hi : i.val+u ≠ x) :
      φ (i.val+(u+-x)) = 0 := by
    rw [← add_assoc,← sub_eq_add_neg]
    exact hz _ (h.mem hu i.property) hi
  by_cases hx : x ∈ X
  · obtain ⟨p,hp',hx'⟩ := h.cover _ hx
    rw [bit,ite_eq_left hx,Complex.ofReal_one,sample,sum_eq_single_of_mem p hp']
    · rw [tsum_eq_single (⟨x-p,hx'⟩ : L)]
      · simp only [← add_assoc,sub_add_cancel,add_neg_cancel,hp]
      intro i hi
      exact hphi p hp' i (fun e => hi (Subtype.ext (eq_sub_iff_add_eq.mpr e)))
    intro u hu hne
    refine (tsum_congr (g:=fun _ => (0:ℂ)) ?_).trans tsum_zero
    intro i
    apply hphi u hu i
    intro he
    apply hne
    apply h.distinct _ hu _ hp'
    have he' : u-p = x-p-i.val := by rw [← he];abel
    rw [he']
    exact L.sub_mem hx' i.property
  rw [bit,ite_eq_right hx,Complex.ofReal_zero,sample]
  apply sum_eq_zero
  intro u hu
  exact (tsum_congr (g:=fun _ => (0:ℂ))
    (fun i => hphi u hu i (fun e => hx (e ▸ h.mem hu i.property)))).trans tsum_zero

theorem Reps.bump [DiscreteTopology J] (h : Reps L X s) (hj : hullZ X ≤ J) (h₀ : 0 ∈ X) :
    ∃ φ : 𝓢(Space d,ℂ), ∀ x ∈ J, sample L s φ (-x) = bit X x := by
  obtain ⟨r,hr,hs⟩ := positive_spacing J
  obtain ⟨φ,_,_,hp,hz⟩ := test_at (g:=fun _ : Space d => 1) continuous_const
    (w:=0) (by norm_num) hr
  refine ⟨φ,fun x hx => h.sample_bit hp fun y hy hn => hz _ ?_⟩
  rw [dist_zero_right,← dist_eq_norm]
  exact hs (hj (in_hull h₀ hy)) hx hn

#print axioms bit_ne
#print axioms Reps.bump
end Sharpness.Packing.Periodic
