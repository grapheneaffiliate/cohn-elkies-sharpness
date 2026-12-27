import CirTwist
import CirCorr

/-! Only residues killed by the clearing factor can have nonzero autocorrelation. -/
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

variable [NeZero q]

theorem Sieve.clear_polar (hs : Sieve L a x n K)
    (hp : ∀ v ∈ L, Multiple q (Bval a y v)) : K • y ∈ mult L q := by
  have h : part q (a • y) ∈ dual L := by
    intro v hv
    obtain ⟨i,hi⟩ := hp v hv
    refine ⟨i,?_⟩
    rw [part,real_inner_smul_left,real_inner_smul_left]
    rw [Bval] at hi
    rw [hi,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
  obtain ⟨z,hz,he⟩ := hs.clear _ h
  change a • z = (K:ℝ) • part q (a • y) at he
  refine ⟨z,hz,?_⟩
  change q • z = K • y
  apply smul_right_injective (Space d) hs.form.pos.ne'
  change a • (q • z) = a • (K • y)
  rw [smul_comm a q,he,smul_comm q (K:ℝ),nat_part,smul_comm a K,Nat.cast_smul_eq_nsmul]

theorem polar_extend (hf : Form (lattice B) a) (u : Residues d q)
    (hc : IsCoprime h (q:ℤ)) (hb : ∀ v, bil B a h q u v = 1) :
    ∀ y ∈ lattice B, Multiple q (Bval a (lift B u) y) := by
  intro y hy
  have h₁ := of_chi_one hc (hf.pair (lift_mem B u) (lift_mem B (reduce B q y))) (hb _)
  have h₂ := hf.B_mult (lift_mem B u) (lift_mod hy q)
  have he (x y z : Space d) :
      Bval a x (y-z) = Bval a x y - Bval a x z := by rw [Bval,Bval,Bval,inner_sub_right,mul_sub]
  rw [he] at h₂
  simpa only [sub_add_cancel] using h₂.add h₁

theorem Sieve.corr_support (hs : Sieve (lattice B) a x n K) (hξ : ξ ∈ dual (lattice B))
    (hc : IsCoprime h (q:ℤ)) (u : Residues d q)
    (hn : corr (finiteTwist B a x h q ξ) u ≠ 0) : K • u = 0 := by
  have hb := corr_nonzero u (fun _ => twist_norm _ _ _ _ _ _) (hs.translate hξ h u)
    (bil_add hs.form h u) hn
  have ht := hs.clear_polar (polar_extend hs.form u hc hb)
  rw [← red_zero ((lattice B).smul_of_tower_mem K (lift_mem B u)),
    red_mul _ _ (lift_mem _ _),red_lift] at ht
  exact ht

#print axioms Sieve.clear_polar
#print axioms polar_extend
#print axioms Sieve.corr_support
end Sharpness.Packing.Periodic.Circle
