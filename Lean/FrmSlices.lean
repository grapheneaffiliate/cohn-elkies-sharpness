import FrmPartial
import FrmShift

/-! In the active slab a difference in either coset is perpendicular to every current axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


variable {e : Orientation}

theorem int_zero {m : ℤ} (h : -1 < (m : ℝ)) (h' : (m : ℝ) < 1) : m = 0 := by
  have : -1 < m := by exact_mod_cast h
  have : m < 1 := by exact_mod_cast h'
  omega

theorem PartialFrame.perp (hf : PartialFrame L e k) (hi : IntegralHull L)
    (hz : Extra L e (x-y)) (h : k+n = 8)
    (hx : box h e x ∈ slab k) (hy : box h e y ∈ slab k) :
    ∀ i : Fin 8, i.val < k → ⟪axis e i,x-y⟫ = 0 := by
  have hh (i : Fin 8) (hlt : i.val < k) :
      let a : ℝ := if i.val = 0 then 1/2 else 1;
      -a < ⟪axis e i,x-y⟫ ∧ ⟪axis e i,x-y⟫ < a := by
    let j : Fin k := ⟨i.val,hlt⟩
    have hau : index h j = i := rfl
    have h1 := (Set.mem_univ_pi.mp hx) j
    have h2 := (Set.mem_univ_pi.mp hy) j
    rw [box_eq,hau] at h1 h2
    rw [inner_sub_right]
    change 0 < _ ∧ _ < width j at h1 h2
    change -width j < _ ∧ _ < width j
    constructor <;> linarith
  have hz0 : ⟪axis e 0,x-y⟫ = 0 := by
    obtain ⟨m,hm⟩ := hf.dot hi hz (i := 0) hf.pos
    have ha := hh 0 hf.pos
    simp only [Fin.val_zero,ite_true] at ha
    have hm0 := int_zero (m := m) (by linarith) (by linarith)
    rw [hm0,Int.cast_zero] at hm
    linarith
  intro i hlt
  obtain ⟨m,hm⟩ := hf.dot hi hz hlt
  rw [hz0,add_zero] at hm
  have ha := hh i hlt
  have hm0 : m = 0 := by
    dsimp only at ha
    split_ifs at ha <;> apply int_zero <;> linarith
  rw [hm,hm0,Int.cast_zero]

theorem diff_extra (hf : PartialFrame L e k) (v w : L × Bool) (x : Space 8) :
    Extra L e (point e x v - point e x w) := by
  rcases v with ⟨v,b⟩
  rcases w with ⟨w,c⟩
  have hv := L.sub_mem v.property w.property
  cases b <;> cases c <;> simp only [point,offset,Bool.false_eq_true,ite_false,ite_true,add_zero]
  · left; rwa [add_sub_add_right_eq_sub]
  · right; convert hv using 1; abel
  · right; convert L.add_mem hv hf.double using 1; abel
  · left; rwa [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]

theorem point_inj (he : EvenGrid L) (e : Orientation) (x : Space 8) :
    Function.Injective (point (L := L) e x) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ h
  have ha := he.not_unit (axis_norm e 0)
  cases b <;> cases c <;> simp [point,offset] at h ⊢
  · exact h
  · exact (ha (by convert L.sub_mem v.property w.property using 1; rw [add_assoc] at h; linear_combination (norm := abel) -h)).elim
  · exact (ha (by convert L.sub_mem w.property v.property using 1; linear_combination (norm := abel) h)).elim
  · exact h


#print axioms int_zero
#print axioms PartialFrame.perp
#print axioms diff_extra
#print axioms point_inj
end Sharpness.Packing.Frame
