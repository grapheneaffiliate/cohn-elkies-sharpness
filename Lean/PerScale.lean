import PerBalance

/-! A grid assertion in integral form coordinates is exactly a grid assertion for the original squared lengths. -/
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

theorem multiple_step (ha : 0 < a) (hx : Multiple (T*E) (Q a x)) :
    OnStep (step a T E) x := by
  obtain ⟨k,hk⟩ := hx
  rw [Q,Nat.cast_mul] at hk
  refine ⟨k,?_⟩
  rw [step,div_mul_eq_mul_div,eq_div_iff ha.ne']
  linarith

theorem MeshPair.steps (h : MeshPair X s L a b N n T E U D)
    (ha : 0 < a) (hb : 0 < b) (he : a*b = N)
    (hx : ∀ x ∈ differences X, Multiple (T*E) (Q a x))
    (hy : ∀ y ∈ live L s n, Multiple (U*D) (Q b y)) :
    ExactSteps (mult L n) s X (step a T E) (step (b*n^2) U D) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.balance ha hb he
  refine ⟨h₁,h₂,h₃,fun x hx' y hy' => multiple_step ha (hx _ ⟨x,hx',y,hy',rfl⟩),?_⟩
  intro w hw
  have hn := NeZero.pos n
  apply multiple_step (by positivity)
  have hv := hy _ (active_iff.mp hw)
  rw [← Nat.cast_smul_eq_nsmul ℝ,Q_smul] at hv
  rwa [show Q (b*n^2) w = (n:ℝ)^2 * Q b w by rw [Q,Q];ring]

theorem MeshPair.dimensions (h : MeshPair X s L a b N n T E U D)
    (ha : Ambient P f X L a b N) (hr : Reps (mult L n) X s)
    (hd : 0 < d) (hp : P.r = unitRadius d)
    (hx : ∀ x ∈ differences X, Multiple (T*E) (Q a x))
    (hy : ∀ y ∈ live L s n, Multiple (U*D) (Q b y)) :
    d = 8 ∨ d = 24 := by
  let _ := ha.discrete
  let _ := ha.full
  exact (h.steps ha.form.pos ha.dualForm.pos ha.prod hx hy).dimensions hr ha.ar hd hp

#print axioms MeshPair.steps
#print axioms MeshPair.dimensions
end Sharpness.Packing.Periodic
