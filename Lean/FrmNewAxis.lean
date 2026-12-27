import FrmSlices
import FrmTent

/-! A maximal frame in the odd neighbor has eight axes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


variable {e : Orientation}

theorem short_unit (he : EvenGrid L) (hz : Extra L e x)
    (h0 : ⟪axis e 0,x⟫ = 0) (h : ‖x‖^2 < 2) (hx : x ≠ 0) :
    ‖x‖ = 1 ∧ x + axis e 0 ∈ L := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rcases hz with hz|hz
  · have hh := he.small hz hx (by nlinarith)
    exact (h.ne hh).elim
  have hn : ‖x + axis e 0‖^2 = ‖x‖^2 + 1 := by
    rw [norm_add_sq_real,real_inner_comm,h0,axis_norm]
    ring
  have hne : x + axis e 0 ≠ 0 := by
    intro hze
    rw [hze,norm_zero] at hn
    nlinarith
  have hh := he.small hz hne (by nlinarith [norm_nonneg (x+axis e 0)])
  exact ⟨by nlinarith,hz⟩

theorem next_axis [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (he : EvenGrid L) (hi : IntegralHull L)
    (hf : PartialFrame L e k) (h8 : k < 8) :
    ∃ z, ‖z‖ = 1 ∧ z + axis e 0 ∈ L ∧ ∀ i : Fin 8, i.val < k → ⟪axis e i,z⟫ = 0 := by
  have h : k + (8-k) = 8 := by omega
  obtain ⟨x,s,hs,hg⟩ := heavy hc h e hf.pos (by omega)
  let p (v : L × Bool) := rest h e (point e x v)
  have hb : ¬∀ v ∈ s, ∀ w ∈ s, v ≠ w → 2 ≤ ‖p v - p w‖^2 :=
    fun hh => hg.not_ge (weighted s p hh)
  push Not at hb
  obtain ⟨v,hv,w,hw,hn,hlt⟩ := hb
  have hne := diff_extra hf v w x
  have hper := hf.perp hi hne h (hs v hv) (hs w hw)
  have hbox : box h e (point e x v) = box h e (point e x w) := by
    funext i
    rw [box_eq,box_eq,← sub_eq_zero,← inner_sub_right]
    exact hper (index h i) i.isLt
  unfold p at hlt
  rw [rest_nonexp h e hbox] at hlt
  have hn' := sub_ne_zero.mpr ((point_inj he e x).ne hn)
  obtain ⟨h1,h2⟩ := short_unit he hne (hper 0 hf.pos) hlt hn'
  exact ⟨_,h1,h2,hper⟩

theorem extend (hf : PartialFrame L e k) (h8 : k < 8)
    (hz : ‖x‖ = 1) (hx : x + axis e 0 ∈ L)
    (ho : ∀ i : Fin 8, i.val < k → ⟪axis e i,x⟫ = 0) :
    ∃ e', PartialFrame L e' (k+1) := by
  let j : Fin 8 := ⟨k,h8⟩
  let T := (ℝ ∙ (axis e j - x))ᗮ.reflection
  let e' := T.symm.trans e
  have ha (i : Fin 8) : axis e' i = T (axis e i) := by simp [e',axis]
  have hb (i : Fin 8) (hi : i.val < k) : axis e' i = axis e i := by
    rw [ha]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,ho i hi,
      axis_pair,ite_eq_right (show i ≠ j from fun e => hi.ne (congrArg Fin.val e)),sub_zero]
  refine ⟨e', by omega, fun i hlt => ?_⟩
  rw [hb 0 hf.pos]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hl|hl
  · rw [hb i hl]; exact hf.mem i hl
  have h' : i = j := Fin.ext hl
  rw [h',ha,show T (axis e j) = x from Submodule.reflection_sub ((axis_norm e j).trans hz.symm)]
  exact hx

theorem complete_frame [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (he : EvenGrid L) (hi : IntegralHull L) :
    ∃ e, PartialFrame L e 8 := by
  suffices ∀ j : ℕ, j ≤ 7 → ∃ e, PartialFrame L e (j+1) from this 7 (by decide)
  intro j
  induction j with
  | zero => exact fun _ => start hc he
  | succ j ih =>
    intro hj
    obtain ⟨e,hf⟩ := ih (by omega)
    obtain ⟨z,hz,hm,ho⟩ := next_axis hc he hi hf (by omega)
    exact extend hf (by omega) hz hm ho


#print axioms short_unit
#print axioms next_axis
#print axioms extend
#print axioms complete_frame
end Sharpness.Packing.Frame
