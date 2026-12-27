import PerResidue

/-! The congruence along the lifted line and its nondegenerate derivative. -/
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
variable {G D E T : ℕ} {e : Space d} {i j k : ℤ}

theorem Direction.linear (h : Direction L a q G e w) (u : ℕ)
    (hx : Multiple q (⟪w,x⟫ - (m*u:ℕ))) (hi : (q:ℤ) ∣ u*i-j) :
    Multiple q (Q a (x+i • e) - (Q a x + (G*m:ℕ)*j)) ∧
      Multiple q (Bval a e (x+i • e) - ((G*m:ℕ)*u:ℕ)) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hi
  obtain ⟨v,hv⟩ := h.null
  have he : Bval a e e = 2*Q a e := by
    rw [Bval,real_inner_self_eq_norm_sq,Q];ring
  have hj := congrArg (Int.cast (R:=ℝ)) (show j = (u:ℤ)*i-q*l by linarith)
  push_cast at hj
  constructor
  · refine ⟨i^2*v+G*(i*k+m*l),?_⟩
    rw [Q_sum,← Int.cast_smul_eq_zsmul ℝ,Q_smul,B_smul_right,B_comm,h.pairing,hv,
      sub_eq_iff_eq_add.mp hk,hj]
    push_cast
    ring
  refine ⟨G*k+2*i*v,?_⟩
  rw [B_comm,B_add,B_comm a x,h.pairing,sub_eq_iff_eq_add.mp hk,← Int.cast_smul_eq_zsmul ℝ,
    B_smul_left,he,hv]
  push_cast
  ring

theorem derivative_factor (h : Multiple q (r-(T*m:ℕ))) (hc : m.Coprime q)
    (hd : n ∣ q) (hr : Multiple n r) : n ∣ T := by
  have h' := hr.sub (h.weaken hd)
  rw [sub_sub_cancel] at h'
  have h'' : (n:ℤ) ∣ ((T*m:ℕ):ℤ) := multiple_int.mp (by rwa [Int.cast_natCast])
  exact (hc.of_dvd_right hd).symm.dvd_of_dvd_mul_right (by exact_mod_cast h'')

theorem Support.shift_mult (h : Support L n X) (hx : x ∈ X) (hz : z ∈ mult L n) :
    x+z ∈ X := by
  obtain ⟨v,hv,rfl⟩ := mem_mult.mp hz
  exact h.shift _ hx _ hv

theorem Support.shift_line (h : Support L n X) [NeZero n] (he : e ∈ L)
    (hz : z ∈ mult L n) (hi : x+(i:ZMod n).val • e ∈ X) : x+z+i • e ∈ X := by
  rw [add_right_comm]
  exact h.shift_mult (h.shift_residue he hi) hz

#print axioms Direction.linear
#print axioms derivative_factor
#print axioms Support.shift_line
end Sharpness.Packing.Periodic
