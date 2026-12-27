import SosJet
import Mathlib.Tactic.LinearCombination

/-! The Laplacian on products of radial powers and directional powers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open Finset Jet
abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ}
def dot (x y : Vec d) : ℝ := ∑ i, x i * y i
def size (x : Vec d) := dot x x

theorem dot_comm (x y : Vec d) : dot x y = dot y x := by simp [dot,mul_comm]

def shift (x : Vec d) (i : Fin d) (r : ℝ) (j : Fin d) :=
  x j + if i = j then r else 0

theorem shift_dot (x y : Vec d) (i : Fin d) (r : ℝ) :
    dot (shift x i r) y = dot x y + r * y i := by
  simp [dot,shift,add_mul,sum_add_distrib,ite_mul]

theorem shift_size (x : Vec d) (i : Fin d) (r : ℝ) :
    size (shift x i r) = size x + 2*x i*r + 1*r^2 := by
  rw [size,size,shift_dot,dot_comm x,shift_dot]
  simp [shift]
  ring

def lap (d : ℕ) : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) where
  toFun f x := ∑ i, 2 * quad (fun r => f (shift x i r))
  map_add' f g := by
    funext x
    change ∑ i, 2 * quad ((fun r => f (shift x i r)) + (fun r => g (shift x i r))) = _
    simp only [map_add,mul_add,sum_add_distrib,Pi.add_apply]
  map_smul' s f := by
    funext x
    change ∑ i, 2 * quad (s • (fun r => f (shift x i r))) =
      s * ∑ i, 2 * quad (fun r => f (shift x i r))
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    ring

def U (d i m : ℕ) : ℝ := 2 * i * ((d:ℝ)+2*i+2*m-2)
def V (m : ℕ) : ℝ := m * ((m:ℝ)-1)

private theorem reduce_lap (i m : ℕ) (u t v : ℝ) :
    d * (2 * (i * u^(i-1)) * t^m) +
      4*i*((i:ℝ)-1)*u^(i-2)*t^m*u +
      4*i*m*u^(i-1)*t^(m-1)*t + m*((m:ℝ)-1)*u^i*t^(m-2)*v =
    U d i m * u^(i-1) * t^m + V m * u^i * t^(m-2) * v := by
  have hi : ((i:ℝ)-1)*u^(i-2)*u = ((i:ℝ)-1)*u^(i-1) ∨ i = 0 := by
    match i with
    | 0 => exact Or.inr rfl
    | 1 => left; simp
    | i+2 => left; simp only [show i+2-2=i by omega,show i+2-1=i+1 by omega,pow_succ];ring
  have hm : (m:ℝ)*t^(m-1)*t = m*t^m := by
    cases m with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel,pow_succ];ring
  unfold U V
  rcases hi with h | rfl
  · linear_combination 4*(i:ℝ)*t^m*h + 4*(i:ℝ)*u^(i-1)*hm
  · simp

theorem lap_pow (y : Vec d) (i m : ℕ) (x : Vec d) :
    lap d (fun z => size z ^ i * dot z y ^ m) x =
    U d i m * size x^(i-1) * dot x y^m + V m * size x^i * dot x y^(m-2) * size y := by
  refine Eq.trans ?_ (reduce_lap (d:=d) i m (size x) (dot x y) (size y))
  set u := size x
  set t := dot x y
  let C := 2 * (i * u^(i-1)) * t^m
  let A := 4*i*((i:ℝ)-1)*u^(i-2)*t^m
  let B := 4*i*m*u^(i-1)*t^(m-1)
  let D := m*((m:ℝ)-1)*u^i*t^(m-2)
  calc
    _ = ∑ j, (C + A*(x j*x j) + B*(x j*y j) + D*(y j*y j)) := by
      change (∑ j, 2 * quad (fun r => size (shift x j r)^i * dot (shift x j r) y^m)) = _
      refine sum_congr rfl fun j _ => ?_
      have hu : Has (fun r => size (shift x j r)) u (2*x j) 1 := by
        simp_rw [shift_size]
        exact poly _ _ _
      have ht : Has (fun r => dot (shift x j r) y) t (y j) 0 := by
        simp_rw [shift_dot,mul_comm _ (y j)]
        simpa using poly t (y j) 0
      change 2 * quad (fun r => size (shift x j r)^i * dot (shift x j r) y^m) = _
      rw [((hu.pow i).mul (ht.pow m)).quad_eq]
      unfold C A B D
      ring
    _ = _ := by
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
      rfl

#print axioms shift_size
#print axioms lap_pow
end Sharpness.Packing.CdLS
