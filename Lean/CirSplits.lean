import CirMaps
import CirOptions

/-! One extra residue splits the first gap of each block of a fixed number of periods. -/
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
open ThetaPhase

variable {D H : ℝ} {Z : ℝ → Prop}

theorem split_pattern (ha : 0 < a) (hD : 0 < D) (hDA : D < A)
    (hK : 0 < K) (he : H = A*K)
    (hz : ∀ i : ℕ, Z (a + A*i)) (h' : ∀ i : ℕ, Z (a + H*i + D)) :
    Pattern Z A D := by
  have hA := hD.trans hDA
  have hH : 0 < H := by rw [he];positivity
  refine ⟨⟨hD,hDA.le,H,_,hH,linear_mesh ha hH,?_⟩,_,linear_mesh ha hA,hz⟩
  intro i
  refine ⟨?_,_,lt_add_of_pos_right _ hD,le_refl _,?_⟩
  · rw [he,mul_assoc,← Nat.cast_mul]
    exact hz _
  have hu : a + H*(↑(i+1:ℕ):ℝ) = a + H*i + A*((↑(K-1:ℕ):ℝ)+1) := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hK,Nat.cast_one,he];ring
  rw [hu]
  refine chain_grid hD hDA _ (h' i) fun j => ?_
  convert hz (K*i+(j+1)) using 1
  rw [he]
  push_cast
  ring

theorem above_mod (ha : 0 < m) (r b : ℝ) : ∃ a : ℝ, b < a ∧ Multiple m (a-r) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast ha
  obtain ⟨i,hi⟩ := exists_nat_gt ((b-r)/m)
  refine ⟨r+m*i,?_,i,by rw [Int.cast_natCast];ring⟩
  linarith [(div_lt_iff₀ hm).mp hi]

theorem offset (hq : 0 < q) (h : ¬ Multiple q r) :
    ∃ D : ℝ, 0 < D ∧ D < q ∧ Multiple q (r-D) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  let i := ⌊r/q⌋
  have hl : (q:ℝ)*i ≤ r := (le_div_iff₀' hp).mp (Int.floor_le _)
  have hh : r < (q:ℝ)*(i+1) := (div_lt_iff₀' hp).mp (Int.lt_floor_add_one _)
  refine ⟨r-q*i,sub_pos.mpr (lt_of_le_of_ne hl (fun e => h ⟨i,e.symm⟩)),
    by linarith,i,by ring⟩

theorem DensePhase.basic {c : ℤ} (h : DensePhase X a q c) (hq : 0 < q) :
    Pattern (Hit X a) q q := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  obtain ⟨u,hu,ht⟩ := above_mod hq c (max b 0)
  have hp : 0 < (q:ℝ) := by positivity
  refine Pattern.single hp le_rfl (linear_mesh ((le_max_right b 0).trans_lt hu) hp) ?_
  intro i
  have hi : 0 ≤ (q:ℝ)*i := by positivity
  refine hb _ (by linarith [(le_max_left b 0).trans hu.le]) ?_
  rw [add_sub_right_comm]
  exact ht.add ⟨i,by rw [Int.cast_natCast]⟩

#print axioms split_pattern
#print axioms above_mod
#print axioms offset
#print axioms DensePhase.basic
end Sharpness.Packing.Periodic.Circle
