import FitRelation

/-! A limiting relation supported over a ball must be an infinitesimal isometry. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

variable {X : ℕ → State d P} {α : ℕ → ℝ} {w₁ w₂ : Space d}

open ContinuousLinearMap

def Skew (K : Op d) := ∀ x, ⟪K x,x⟫ = 0

theorem by_basis {x y : Space d} (he : ∀ i, ⟪basis d i,x⟫ = ⟪basis d i,y⟫) : x = y := by
  calc
    x = ∑ i, ⟪basis d i,x⟫ • basis d i := (basis_sum _).symm
    _ = ∑ i, ⟪basis d i,y⟫ • basis d i := sum_congr rfl (fun i _ => by rw [he i])
    _ = y := basis_sum _

theorem columns_basis (u : Fin d → Space d) (i : Fin d) :
    columns u (basis d i) = u i :=
  (basis d).toBasis.constr_basis ℝ u i

theorem cross (h : Related X) {b : Space d} (hb : Realized X 0 b)
    (hu : Realized X u w₁) (hv : Realized X v w₂) :
    ⟪w₁-b,v⟫ = ⟪b-w₂,u⟫ := by
  have h₁ := h _ _ _ _ hb hu
  have h₂ := h _ _ _ _ hb hv
  have h₃ := h _ _ _ _ hu hv
  simp only [sub_zero,inner_sub_left,inner_sub_right] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem extend_skew {K : Op d} (he : ∀ x, ‖x‖ < 1/32 → ⟪K x,x⟫ = 0) : Skew K := by
  intro x
  let t := (1:ℝ)/(64*(‖x‖+1))
  have ht : 0 < t := by unfold t;positivity
  have hn : ‖t • x‖ < 1/32 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    field_simp
    linarith [norm_nonneg x]
  have h := he _ hn
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht.ne')).resolve_left ht.ne'

theorem rigid_relation (hr : Tendsto (fun n => (X n).R) atTop atTop) (h : Related X) :
    ∃ (b : Space d) (K : Op d), Skew K ∧ ∀ u w, Realized X u w → w = b + K u := by
  obtain ⟨b,hb⟩ := realize hr (show ‖(0:Space d)‖ < 1/32 by norm_num)
  have hd (i : Fin d) : ‖((1/64:ℝ) • basis d i)‖ < 1/32 := by
    rw [norm_smul,basis_unit,Real.norm_eq_abs]
    norm_num
  choose a ha using fun i => realize hr (hd i)
  let K := adjoint (columns (fun i => (64:ℝ) • (b-a i)))
  have hk (u w : Space d) (hw : Realized X u w) : w - b = K u := by
    apply by_basis
    intro i
    have he := cross h hb hw (ha i)
    rw [real_inner_smul_right] at he
    unfold K
    rw [real_inner_comm (w-b),adjoint_inner_right,
      columns_basis,real_inner_smul_left]
    linarith only [he]
  refine ⟨b,K,extend_skew ?_,fun u w hw => by rw [← hk u w hw];abel⟩
  intro x hx
  obtain ⟨w,hw⟩ := realize hr hx
  have he := h _ _ _ _ hb hw
  rwa [sub_zero,hk x w hw] at he

#print axioms rigid_relation
end RigidPair
end Sharpness.Packing.Rigid
