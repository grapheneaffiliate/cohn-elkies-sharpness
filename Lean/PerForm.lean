import PerMult

/-! Integral scaled half norms, pairings, and the reciprocal scaling integer. -/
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

def Q (a : ℝ) (x : Space d) := a/2 * ‖x‖^2
def Bval (a : ℝ) (x y : Space d) := a * ⟪x,y⟫

structure Form (L : Submodule ℤ (Space d)) (a : ℝ) : Prop where
  pos : 0 < a
  integral : ∀ x ∈ L, ∃ k : ℤ, Q a x = k

theorem Q_sum (a : ℝ) (x y : Space d) : Q a (x+y) = Q a x + Q a y + Bval a x y := by
  unfold Q Bval
  rw [norm_add_sq_real];ring

theorem Q_smul (a u : ℝ) (x : Space d) : Q a (u • x) = u^2 * Q a x := by
  unfold Q
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring

theorem Form.pair (h : Form L a) (hx : x ∈ L) (hy : y ∈ L) :
    ∃ k : ℤ, Bval a x y = k := by
  obtain ⟨i,hi⟩ := h.integral _ hx
  obtain ⟨j,hj⟩ := h.integral _ hy
  obtain ⟨k,hk⟩ := h.integral _ (L.add_mem hx hy)
  rw [Q_sum] at hk
  exact ⟨k-i-j,by push_cast;linarith⟩

theorem Form.to_dual (h : Form L a) (hx : x ∈ L) : a • x ∈ dual L := by
  intro y hy
  obtain ⟨k,hk⟩ := h.pair hx hy
  exact ⟨k,by rw [real_inner_smul_left];exact hk⟩

theorem Form.from_integral (ha : 0 < a) (h : IntegralAt L a) : Form L (2/a) := by
  refine ⟨by positivity,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := h _ hx _ hx
  rw [real_inner_self_eq_norm_sq] at hk
  exact ⟨k,by rw [Q,hk];field_simp⟩

theorem index_multiple [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology J] [IsZLattice ℝ J] (h : J ≤ L) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ L, n • x ∈ J := by
  have hp := div_pos (ZLattice.covolume_pos J volume) (ZLattice.covolume_pos L volume)
  rw [ZLattice.covolume_div_covolume_eq_relIndex' J L h] at hp
  refine ⟨J.toAddSubgroup.relIndex L.toAddSubgroup,by exact_mod_cast hp,fun x hx => ?_⟩
  exact J.toAddSubgroup.nsmul_relIndex_mem (K:=L.toAddSubgroup) hx

theorem Form.duality [DiscreteTopology L] [IsZLattice ℝ L] (h : Form L a) :
    ∃ (b : ℝ) (N : ℕ), Form (dual L) b ∧ 0 < N ∧ a*b = N := by
  let J := L.map ((a • LinearMap.id : Space d →ₗ[ℝ] Space d).restrictScalars ℤ)
  have hm (y : Space d) : y ∈ J ↔ ∃ x ∈ L, a • x = y := Iff.rfl
  have hj : J ≤ dual L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (hm y).mp hy
    exact h.to_dual hx
  let _ := discrete_mono hj
  have ha := h.pos
  have hf : IsZLattice ℝ J := by
    constructor
    apply top_unique
    rw [← IsZLattice.span_top (K:=ℝ) (L:=L)]
    apply Submodule.span_le.mpr
    intro x hx
    let V := Submodule.span ℝ (J : Set (Space d))
    have hev : a • x ∈ V := Submodule.subset_span ((hm _).mpr ⟨x,hx,rfl⟩)
    exact (inv_smul_smul₀ ha.ne' x) ▸ V.smul_mem a⁻¹ hev
  let _ := hf
  obtain ⟨n,hn,h'⟩ := index_multiple hj
  refine ⟨2*n/a,2*n,⟨by positivity,?_⟩,by positivity,by push_cast;field_simp⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := (hm _).mp (h' _ hx)
  obtain ⟨k,hk⟩ := dual_pair hx hy
  have h₁ := congrArg (fun z => ⟪x,z⟫) he
  rw [real_inner_smul_right,hk,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h₁
  refine ⟨k,?_⟩
  unfold Q
  field_simp
  linarith only [h₁]

#print axioms Form.pair
#print axioms Form.duality
end Sharpness.Packing.Periodic
