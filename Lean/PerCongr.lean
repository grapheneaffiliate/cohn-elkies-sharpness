import PerSmooth

/-! The scaled quadratic form and its polarization respect lattice congruences. -/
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

theorem Multiple.integral (h : Multiple n a) : ∃ k : ℤ, a = k := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨n*k,by push_cast;rfl⟩

theorem Multiple.coprime (hc : n.Coprime m) (h : Multiple n a) (h' : Multiple m a) :
    Multiple (n*m) a := by
  obtain ⟨k,rfl⟩ := h.integral
  rw [multiple_int,Int.natCast_mul]
  exact hc.isCoprime.mul_dvd (multiple_int.mp h) (multiple_int.mp h')

theorem B_smul_left (a r : ℝ) (x y : Space d) :
    Bval a (r • x) y = r * Bval a x y := by
  rw [Bval,Bval,real_inner_smul_left,mul_left_comm]

theorem B_smul_right (a r : ℝ) (x y : Space d) :
    Bval a x (r • y) = r * Bval a x y := by
  rw [Bval,Bval,real_inner_smul_right,mul_left_comm]

theorem B_comm (a : ℝ) (x y : Space d) : Bval a x y = Bval a y x := by
  rw [Bval,Bval,real_inner_comm]

theorem B_add (a : ℝ) (x y z : Space d) :
    Bval a (x+y) z = Bval a x z + Bval a y z := by
  rw [Bval,Bval,Bval,inner_add_left,mul_add]

theorem Form.B_mult (h : Form L a) (hx : x ∈ L) (hy : y ∈ mult L n) :
    Multiple n (Bval a x y) := by
  obtain ⟨z,hz,rfl⟩ := mem_mult.mp hy
  obtain ⟨k,hk⟩ := h.pair hx hz
  exact ⟨k,by rw [← Nat.cast_smul_eq_nsmul ℝ,B_smul_right,hk]⟩

theorem Form.Q_mult (h : Form L a) (hx : x ∈ mult L n) : Multiple (n^2) (Q a x) := by
  obtain ⟨z,hz,rfl⟩ := mem_mult.mp hx
  obtain ⟨k,hk⟩ := h.integral _ hz
  exact ⟨k,by rw [← Nat.cast_smul_eq_nsmul ℝ,Q_smul,hk,Nat.cast_pow]⟩

theorem Form.Q_diff (h : Form L a) (hx : x ∈ L) (hz : z-x ∈ mult L n) :
    Multiple n (Q a z - Q a x) := by
  have hd := ((h.Q_mult hz).weaken (dvd_pow_self n (by decide : 2 ≠ 0))).add (h.B_mult hx hz)
  rwa [← add_sub_cancel_left (Q a x) (Q a (z-x) + Bval a x (z-x)),← add_assoc,
    ← Q_sum,add_sub_cancel] at hd

theorem Form.B_diff (h : Form L a) (hx : x ∈ L) (hy : y ∈ L)
    (hz : z-x ∈ mult L n) (hw : w-y ∈ mult L n) :
    Multiple n (Bval a z w - Bval a x y) := by
  have hw' : w ∈ L := by simpa using L.add_mem (mult_le _ _ hw) hy
  have hd := (h.B_mult hw' hz).add (h.B_mult hx hw)
  rw [B_comm a w] at hd
  have eq : Bval a (z-x) w + Bval a x (w-y) = Bval a z w - Bval a x y := by
    simp only [Bval,inner_sub_left,inner_sub_right];ring
  rwa [eq] at hd

#print axioms Multiple.coprime
#print axioms Form.Q_diff
#print axioms Form.B_diff
end Sharpness.Packing.Periodic
