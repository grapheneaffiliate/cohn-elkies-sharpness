import PerLine

/-! All cyclic phases have lifts with a simultaneous bound on the gradient divisor. -/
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

variable [NeZero n]

def Local (L : Submodule ℤ (Space d)) (a : ℝ) (n T : ℕ) (X : Set (Space d))
    (r : ℝ) : Prop :=
  ∃ y ∈ X, Multiple (n^6) (Q a y-r) ∧
    ∃ e ∈ L, ∀ k : ℕ, k ∣ n^6 → Multiple k (Bval a e y) → k ∣ T

theorem Selected.local_lifts (hc : Selected n D E X e w) (hf : Form L a)
    (hs : Support L n X) (hd : Direction L a (n^6) G e w) :
    ∃ (c : ℤ) (F : ZMod n → ℝ), F 0 ≠ 0 ∧ Cyclic.GapResult F E ∧
      ∀ j : ℤ, F j ≠ 0 → Local L a n (G*(n/D)) X (c+(↑(G*(n/D)):ℝ)*j) := by
  obtain ⟨x,u,F,hx,hu,h0,hg,hx'⟩ := hc.lift
  let U := (u:ZMod n).val
  let m := n/D
  have hu' : coord n ⟪w,x⟫ = (↑((m*U:ℕ):ℤ) : ZMod n) := by
    dsimp only [m,U]
    rw [Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,hu]
  obtain ⟨z,hz,hz'⟩ := hd.adjust (hs.sub hx) hu'
  rw [Int.cast_natCast] at hz'
  obtain ⟨c,hc⟩ := hf.integral _ (hs.sub (hs.shift_mult hx hz))
  refine ⟨c,F,h0,hg,fun j hj => ?_⟩
  obtain ⟨i,hi,hij⟩ := unit_solution u j 6 (by decide)
  have hp : x+z+i • e ∈ X := hs.shift_line hd.along hz (by rw [hi];exact hx' j hj)
  obtain ⟨hQ,hB⟩ := hd.linear U hz' hij
  rw [hc] at hQ
  exact ⟨_,hp,hQ,e,hd.along,fun k hk => derivative_factor hB
    ((ZMod.val_coe_unit_coprime u).pow_right 6) hk⟩

def LocalMesh (L : Submodule ℤ (Space d)) (a : ℝ) (n T E : ℕ) [NeZero n]
    (X : Set (Space d)) : Prop :=
  0 < T ∧ T ∣ n^2 ∧ 0 < E ∧ E ∣ n ∧
  ∃ (c : ℤ) (F : ZMod n → ℝ), F 0 ≠ 0 ∧ Cyclic.GapResult F E ∧
    ∀ j : ℤ, F j ≠ 0 → Local L a n T X (c+(T:ℝ)*j)

theorem Selected.mesh (hc : Selected n D E X e w) (hf : Form L a) (hs : Support L n X)
    (hd : Direction L a (n^6) G e w) (hG : G ∣ n) (hE : E ∣ n) :
    LocalMesh L a n (G*(n/D)) E X := by
  have hp := NeZero.pos n
  have ht : G*(n/D) ∣ n^2 := by
    rw [sq]
    exact Nat.mul_dvd_mul hG (Nat.div_dvd_of_dvd hc.2.1)
  exact ⟨Nat.pos_of_dvd_of_pos ht (by positivity),ht,Nat.pos_of_dvd_of_pos hE hp,hE,
    hc.local_lifts hf hs hd⟩

#print axioms Selected.local_lifts
#print axioms Selected.mesh
end Sharpness.Packing.Periodic
