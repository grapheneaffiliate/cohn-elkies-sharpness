import PerMax

/-! Multipleisibility of real-valued integral forms and polarization of a ternary restriction. -/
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

def Multiple (n : ℕ) (r : ℝ) := ∃ k : ℤ, r = n*k

theorem multiple_zero (n : ℕ) : Multiple n 0 := ⟨0,by simp⟩

theorem Multiple.add (ha : Multiple n a) (hb : Multiple n b) : Multiple n (a+b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j,by push_cast;ring⟩

theorem Multiple.sub (ha : Multiple n a) (hb : Multiple n b) : Multiple n (a-b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i-j,by push_cast;ring⟩

theorem Multiple.mul (ha : Multiple n a) (i : ℤ) : Multiple n (i*a) := by
  obtain ⟨k,rfl⟩ := ha
  exact ⟨i*k,by push_cast;ring⟩

theorem Multiple.weaken (ha : Multiple n a) (hm : m ∣ n) : Multiple m a := by
  obtain ⟨k,rfl⟩ := hm
  obtain ⟨i,rfl⟩ := ha
  exact ⟨k*i,by push_cast;ring⟩

theorem multiple_int {i : ℤ} : Multiple n (i:ℝ) ↔ (n:ℤ) ∣ i := by
  unfold Multiple
  constructor
  · rintro ⟨k,hk⟩;exact ⟨k,by exact_mod_cast hk⟩
  rintro ⟨k,hk⟩;exact ⟨k,by exact_mod_cast hk⟩

def mix (x y z : Space d) (i j k : ℤ) := i • x + j • y + k • z

theorem mix_mem (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) (i j k : ℤ) :
    mix x y z i j k ∈ L :=
  L.add_mem (L.add_mem (L.smul_mem i hx) (L.smul_mem j hy)) (L.smul_mem k hz)

theorem inner_mix (w x y z : Space d) (i j k : ℤ) :
    ⟪w,mix x y z i j k⟫ = i*⟪w,x⟫ + j*⟪w,y⟫ + k*⟪w,z⟫ := by
  simp only [mix,← Int.cast_smul_eq_zsmul ℝ,inner_add_right,real_inner_smul_right]

theorem B_mix (a : ℝ) (w x y z : Space d) (i j k : ℤ) :
    Bval a (mix x y z i j k) w = i*Bval a x w+j*Bval a y w+k*Bval a z w := by
  simp only [Bval,mix,← Int.cast_smul_eq_zsmul ℝ,inner_add_left,real_inner_smul_left]
  ring

theorem Q_mix (a : ℝ) (x y z : Space d) (i j k : ℤ) :
    Q a (mix x y z i j k) = Q a x*i^2 + Q a y*j^2 + Q a z*k^2 +
      Bval a x y*i*j + Bval a x z*i*k + Bval a y z*j*k := by
  simp only [mix,← Int.cast_smul_eq_zsmul ℝ,Q_sum,Q_smul,Bval,inner_add_left,
    real_inner_smul_left,real_inner_smul_right]
  ring

#print axioms Multiple.weaken
#print axioms multiple_int
#print axioms inner_mix
#print axioms Q_mix
end Sharpness.Packing.Periodic
