import CirContent

/-! Clearing a translated form by the common derivative divisor. -/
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

theorem scale_Q (a : ℝ) (U : ℕ) (x : Space d) : Q (a*U) x = U*Q a x := by
  rw [Q,Q];ring

theorem scale_form (hf : Form L a) (hu : 0 < U) : Form L (a*U) := by
  refine ⟨mul_pos hf.pos (by positivity),fun y hy => ?_⟩
  obtain ⟨i,hi⟩ := hf.integral y hy
  exact ⟨U*i,by rw [scale_Q,hi];push_cast;rfl⟩

theorem translated_Q (hm : 0 < m) (he : G*U = m) (a : ℝ) (x y : Space d) :
    Q a (x+m • y) = ((m:ℝ)*G) * Q (a*U) (part m x+y) := by
  have ht : (G:ℝ)*U = m := by exact_mod_cast he
  have hu : (m:ℝ) • (part m x+y) = x+m • y := by
    let _ : NeZero m := ⟨hm.ne'⟩
    rw [smul_add,Nat.cast_smul_eq_nsmul,nat_part,Nat.cast_smul_eq_nsmul]
  rw [← hu,Q_smul,scale_Q]
  linear_combination -(m:ℝ)*Q a (part m x+y) * ht

theorem translated_B (hm : 0 < m) (he : G*U = m) (a : ℝ) (x y : Space d) :
    (G:ℝ) * Bval (a*U) (part m x) y = Bval a x y := by
  have ht : (G:ℝ)*U = m := by exact_mod_cast he
  rw [part,B_smul_left,Bval,Bval]
  calc
    _ = ((G:ℝ)*U) * (m:ℝ)⁻¹ * (a*⟪x,y⟫) := by ring
    _ = _ := by rw [ht,mul_inv_cancel₀ (by positivity),one_mul]

theorem Content.linear (h : Content L a x m G) (hm : 0 < m) (he : G*U = m) :
    (a*U) • part m x ∈ dual L := by
  intro y hy
  obtain ⟨i,hi⟩ := h.all y hy
  refine ⟨i,?_⟩
  rw [real_inner_smul_left]
  change Bval (a*U) (part m x) y = _
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.pos.ne' : (G:ℝ) ≠ 0)
    ((translated_B hm he _ _ _).trans hi)

theorem Content.unit (h : Content L a x m G) (hm : 0 < m) (he : G*U = m) (hn : n ∣ U) :
    ∃ y ∈ L, Multiple n (Bval (a*U) (part m x) y - 1) := by
  obtain ⟨y,hy,i,hi⟩ := h.some
  refine ⟨y,hy,Multiple.weaken (n:=U) ⟨-i,?_⟩ hn⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.pos.ne' : (G:ℝ) ≠ 0)
  have ht : (G:ℝ)*U = m := by exact_mod_cast he
  rw [mul_sub,translated_B hm he,← mul_assoc,ht,Int.cast_neg]
  linarith

#print axioms translated_Q
#print axioms translated_B
#print axioms Content.linear
#print axioms Content.unit
end Sharpness.Packing.Periodic.Circle
