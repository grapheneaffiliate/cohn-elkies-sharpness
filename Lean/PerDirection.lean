import PerAmbient

/-! A single isotropic vector fixes the two pairing scales. -/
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

variable {G D E : ℕ} {e : Space d}

structure Direction (L : Submodule ℤ (Space d)) (a : ℝ) (q G : ℕ) (e w : Space d) : Prop where
  along : e ∈ L
  normal : w ∈ dual L
  eq : a • e = (G:ℝ) • w
  null : Multiple q (Q a e)
  unit : ∃ v ∈ L, Multiple q (⟪w,v⟫ - 1)

theorem Direction.pairing (h : Direction L a q G e w) (x : Space d) :
    Bval a e x = G*⟪w,x⟫ := by
  rw [Bval,← real_inner_smul_left,h.eq,real_inner_smul_left]

theorem Ambient.directions (h : Ambient P f X L a b N) (hd : 5 ≤ d)
    (q : ℕ) (hq : 0 < q) :
    ∃ e w, Direction L a q 1 e w ∧ Direction (dual L) b q N w e := by
  let _ := h.discrete
  let _ := h.full
  obtain ⟨e,he,v,hv,heq,hb⟩ := h.sat.null_pair hd q hq
  refine ⟨e,a • e,⟨he,h.form.to_dual he,by simp,heq,v,hv,?_⟩,
    h.form.to_dual he,by rw [dual_dual];exact he,?_,?_,_,h.form.to_dual hv,?_⟩
  · rw [real_inner_smul_left];exact hb
  · rw [smul_smul,mul_comm,h.prod]
  · have he' : Q b (a • e) = (N:ℝ) * Q a e := by
      rw [Q_smul,Q,Q,← h.prod];ring
    rw [he']
    simpa only [Int.cast_natCast] using heq.mul N
  rw [real_inner_smul_right]
  exact hb

theorem Ambient.paired_directions (h : Ambient P f X L a b N) (hd : 5 ≤ d)
    [NeZero n] (hr : Reps (mult L n) X s) (q : ℕ) (hq : 0 < q) :
    ∃ e w D E, Direction L a q 1 e w ∧ Direction (dual L) b q N w e ∧
      Selected n D E (differences X) e w ∧ Selected n E D (live L s n) w e := by
  let _ := h.discrete
  let _ := h.full
  obtain ⟨e,w,he,hw⟩ := h.directions hd q hq
  obtain ⟨D,E,hD,hE⟩ := hr.paired h.inc h.ar.rooted he.along he.normal
  exact ⟨e,w,D,E,he,hw,hD,hE⟩

#print axioms Direction.pairing
#print axioms Ambient.directions
#print axioms Ambient.paired_directions
end Sharpness.Packing.Periodic
