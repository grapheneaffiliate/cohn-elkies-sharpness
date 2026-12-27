import CirInsert

/-! Iterating the shorter cyclic window gives a uniformly shortened mesh. -/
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

variable {E : ℕ} [NeZero n] {F : ZMod n → ℝ}

omit [NeZero n] in
theorem walk (h0 : F 0 ≠ 0)
    (h : ∀ z : ZMod n, ∃ i : ℕ, 0 < i ∧ i < E ∧ F (z+i) ≠ 0) :
    ∃ u : ℕ → ℕ, ∀ i : ℕ, F (u i) ≠ 0 ∧ u i + 1 ≤ u (i+1) ∧ u (i+1) < u i + E := by
  choose k hk hl hv using h
  let u (i : ℕ) := Nat.rec (motive:=fun _ => ℕ) 0 (fun _ j => j+k j) i
  have hs (i : ℕ) : u (i+1) = u i + k (u i) := rfl
  refine ⟨u,fun i => ⟨?_,?_,?_⟩⟩
  · cases i with
    | zero => simpa only [show u 0 = 0 from rfl,Nat.cast_zero] using h0
    | succ i => rw [hs,Nat.cast_add];exact hv _
  · rw [hs];exact Nat.add_le_add_left (hk _) _
  rw [hs];exact Nat.add_lt_add_left (hl _) _

theorem short_mesh (hT : 0 < T) (h0 : F 0 ≠ 0)
    (h : ∀ z : ZMod n, ∃ i : ℕ, 0 < i ∧ i < E ∧ F (z+i) ≠ 0)
    (hh : ∀ᶠ r : ℝ in atTop, ∀ j : ℤ, F j ≠ 0 → r = c+(T:ℝ)*j → Hit X a r) :
    ∃ D : ℝ, D < (↑(T*E):ℝ) ∧ Pattern (Hit X a) (↑(T*E)) D := by
  obtain ⟨u,hu⟩ := walk h0 h
  obtain ⟨_,h₀,h₁,_⟩ := h 0
  have hE : 1 < (E:ℝ) := by exact_mod_cast (show 1 < E by omega)
  have ht : 0 < (T:ℝ) := by positivity
  let D := (T:ℝ) * (E-1)
  have hd : D < (↑(T*E):ℝ) := by unfold D;rw [Nat.cast_mul];nlinarith
  obtain ⟨b,hb⟩ := eventually_atTop.1 hh
  obtain ⟨v,hv,k,hk⟩ := above_mod (Nat.mul_pos hT (NeZero.pos n)) c (max b 0)
  let w (i : ℕ) := v+(T:ℝ)*u i
  have hw (i) : max b 0 < w i := hv.trans_le (le_add_of_nonneg_right (by positivity))
  have hw' : Mesh w D := by
    refine mesh_of_increments ht ((le_max_right _ _).trans_lt (hw 0)) (fun i => ?_)
    obtain ⟨_,hl,hr⟩ := hu i
    have hl' : (u i:ℝ)+1 ≤ u (i+1) := by exact_mod_cast hl
    have hr' : (u (i+1):ℝ)+1 ≤ (u i:ℝ)+E := by exact_mod_cast hr
    dsimp only [w,D]
    constructor <;> nlinarith
  refine ⟨D,hd,Pattern.single (mul_pos ht (sub_pos.mpr hE)) hd.le hw' ?_⟩
  intro i
  apply hb _ ((le_max_left _ _).trans (hw i).le) ((n:ℤ)*k+u i)
  · simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,zero_add] using (hu i).1
  dsimp only [w]
  rw [Nat.cast_mul] at hk
  push_cast
  linarith

#print axioms walk
#print axioms short_mesh
end Sharpness.Packing.Periodic.Circle
