import PerLocal

/-! The two local meshes have exactly reciprocal gap bounds in the original normalization. -/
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

variable {U : ℕ} [NeZero n]

structure MeshPair (X : Set (Space d)) (s : Finset (Space d)) (L : Submodule ℤ (Space d))
    (a b : ℝ) (N n T E U D : ℕ) [NeZero n] : Prop where
  physical : LocalMesh L a n T E (differences X)
  spectral : LocalMesh (dual L) b n U D (live L s n)
  eq : T*E*(U*D) = N*n^2

theorem Ambient.paired_mesh (h : Ambient P f X L a b N) (hd : 5 ≤ d)
    (hr : Reps (mult L n) X s) (hN : N ∣ n) :
    ∃ T E U D, MeshPair X s L a b N n T E U D := by
  have hn := NeZero.pos n
  obtain ⟨e,w,D,E,h₁,h₂,hD,hE⟩ := h.paired_directions hd hr (n^6) (by positivity)
  refine ⟨_,E,_,D,hD.mesh h.form (hr.space_support h.inc h.ar.rooted) h₁ (one_dvd _) hE.2.1,
    hE.mesh h.dualForm (hr.freq_support h.inc h.ar.rooted) h₂ hN hD.2.1,?_⟩
  calc
    _ = N*(n/D*D)*(n/E*E) := by ring
    _ = _ := by rw [Nat.div_mul_cancel hD.2.1,Nat.div_mul_cancel hE.2.1,sq,mul_assoc]

def step (a : ℝ) (T E : ℕ) := 2*((T:ℝ)*E)/a

theorem MeshPair.balance (h : MeshPair X s L a b N n T E U D)
    (ha : 0 < a) (hb : 0 < b) (he : a*b = N) :
    0 < step a T E ∧ 0 < step (b*n^2) U D ∧ step a T E * step (b*n^2) U D = 4 := by
  have hn := NeZero.pos n
  have ht := h.physical.1
  have hu := h.spectral.1
  have hd := h.spectral.2.2.1
  have hf := h.physical.2.2.1
  have he' := congrArg (Nat.cast (R:=ℝ)) h.eq
  push_cast at he'
  rw [← he] at he'
  unfold step
  refine ⟨by positivity,by positivity,?_⟩
  field_simp
  nlinarith only [he']

#print axioms Ambient.paired_mesh
#print axioms MeshPair.balance
end Sharpness.Packing.Periodic
