import CirRemainder
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! A rational cover of the full integration interval with no disjointness assumption. -/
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

def window : Set ℝ := Set.Icc (-(1/2)) (1/2)

theorem width_le (hR : 0 < R) (hq : 0 < q) (hr : (q:ℝ) ≤ R)
    (hb : |β| ≤ 1/(R*q)) : width R β q ≤ widthCap := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h : (q:ℝ)/R * |R^2*β| ≤ 1 := by
    rw [abs_mul,abs_of_pos (pow_pos hR 2)]
    calc
      _ ≤ (q:ℝ)/R * (R^2*(1/(R*q))) := by gcongr
      _ = 1 := by field_simp
  apply (mul_le_mul_of_nonneg_left (Z_upper (R^2*β)) (by positivity :
    0 ≤ (q:ℝ)/R)).trans
  unfold widthCap
  have h₁ : (q:ℝ)/R ≤ 1 := (div_le_one hR).mpr hr
  linarith only [h₁,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*π)]

theorem cover (hR : 4 ≤ R) (ht : t ∈ window) (ht' : 1/R < |t|) :
    ∃ q ∈ Finset.Icc 2 ⌊R⌋₊, ∃ h ∈ Finset.Icc (-(q:ℤ)) q, IsCoprime h (q:ℤ) ∧
      width R (t-h/q) q ≤ widthCap := by
  have hR' : 0 < R := by linarith
  obtain ⟨p,hp,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le t
    (Nat.floor_pos.mpr (by linarith : 1 ≤ R))
  have hpd := p.den_pos
  have hd : 0 < (p.den:ℝ) := by exact_mod_cast hpd
  have hc : |t-(p:ℝ)| ≤ 1/(R*p.den) :=
    hp.trans (by have := Nat.lt_floor_add_one R;gcongr)
  have hh : |(p:ℝ)| < 1 := by
    have hp1 : 1 ≤ (p.den:ℝ) := by exact_mod_cast hpd
    have hu : 1/(R*p.den) ≤ 1/4 := by gcongr;nlinarith
    have ht0 : |t| ≤ 1/2 := abs_le.mpr ht
    linarith [abs_sub_abs_le_abs_sub (p:ℝ) t,abs_sub_comm (p:ℝ) t]
  rw [Rat.cast_def,abs_div,abs_of_pos hd,div_lt_one hd,← Int.cast_abs] at hh
  have hh' : |p.num| < (p.den:ℤ) := by exact_mod_cast hh
  have h2 : 2 ≤ p.den := by
    by_contra! hl
    have he : p.den = 1 := by omega
    have hz : p.num = 0 := by rw [abs_lt] at hh';omega
    rw [Rat.cast_def,hz,Int.cast_zero,zero_div,sub_zero,he,Nat.cast_one,mul_one] at hc
    exact ht'.not_ge hc
  refine ⟨p.den,Finset.mem_Icc.mpr ⟨h2,hq⟩,p.num,
    Finset.mem_Icc.mpr (abs_le.mp hh'.le),?_,?_⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact p.reduced
  rw [← Rat.cast_def]
  exact width_le hR' hpd ((Nat.cast_le.mpr hq).trans (Nat.floor_le hR'.le)) hc

#print axioms width_le
#print axioms cover
end Sharpness.Packing.Periodic.Circle
