import CryPowers

/-! Quantitative contraction of commutators, including the translations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

theorem bracket_tilt (hs : Tilt S.O (1/16)) (ht : Tilt T.O q) (hq : 0 ≤ q) :
    Tilt (bracket S T).O (q/8) := by
  intro x
  obtain ⟨y,rfl⟩ := T.O.surjective x
  obtain ⟨z,rfl⟩ := S.O.surjective y
  rw [bracket_rot,T.O.norm_map,S.O.norm_map]
  have he : S.O (T.O z) - T.O (S.O z) =
      (S.O (T.O z-z) - (T.O z-z)) - (T.O (S.O z-z) - (S.O z-z)) := by
    rw [map_sub,map_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith only [hs (T.O z-z),ht (S.O z-z),ht z,mul_le_mul_of_nonneg_left (hs z) hq]

theorem bracket_shift (S T : Motion d) :
    (bracket S T).b =
      (S.O T.b - T.b) - (T.O S.b - S.b) -
      ((bracket S T).O (T S.b) - T S.b) := by
  have he := bracket_apply S T 0
  rw [motion_zero,motion_zero] at he
  change (bracket S T).O (T S.b) + (bracket S T).b = S T.b at he
  rw [eq_sub_of_add_eq' he]
  change S.O T.b + S.b - _ = _ - _ - (_ - (T.O S.b + T.b))
  abel

structure Size (T : Motion d) (K q : ℝ) : Prop where
  tilt : Tilt T.O q
  shift : ‖T.b‖ ≤ q*K

theorem Size.step (hs : Size S K (1/16)) (ht : Size T K q) (hK : 0 ≤ K)
    (hq : 0 ≤ q) (hq' : q ≤ 1/16) : Size (bracket S T) K (q/2) := by
  have hr := bracket_tilt hs.tilt ht.tilt hq
  refine ⟨fun x => (hr x).trans (mul_le_mul_of_nonneg_right (by linarith)
    (norm_nonneg _)),?_⟩
  have hb : ‖T S.b‖ ≤ K := by
    change ‖T.O S.b+T.b‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [T.O.norm_map]
    linarith only [hs.shift,ht.shift,mul_le_mul_of_nonneg_right hq' hK,hK]
  rw [bracket_shift]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (hr (T S.b))).trans ?_)
  linarith only [hs.tilt T.b,ht.tilt S.b,ht.shift,mul_le_mul_of_nonneg_left hs.shift hq,
    mul_le_mul_of_nonneg_left hb hq,mul_nonneg hq hK]

#print axioms bracket_tilt
#print axioms Size.step
end Sharpness.Packing.Horizon.Crystal
