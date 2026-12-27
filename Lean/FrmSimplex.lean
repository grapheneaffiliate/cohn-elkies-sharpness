import FrmAverage

/-! Four nearby lattice vectors in dimension eight give a vector of squared length four. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


theorem four_points [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) :
    ∃ (x : Space 8) (s : Finset L), 4 < s.card ∧ ∀ v ∈ s, ‖(v : Space 8)+x‖ < 1 := by
  classical
  by_contra! hh
  let B := ball (0 : Space 8) 1
  let f := B.indicator (fun _ => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator measurableSet_ball
  have hn (x) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have h := average hc hm hn 4 (by
    intro x s
    let t := s.filter (fun v => (v.val + x) ∈ B)
    have ht : t.card ≤ 4 := by
      by_contra! h
      obtain ⟨v,hv,he⟩ := hh x t h
      have hb : (v.val + x) ∈ ball (0:Space 8) 1 := (mem_filter.mp hv).2
      exact he.not_gt (by simpa [mem_ball] using hb)
    calc
      _ = (t.card:ℝ) := by simp [f,t,Set.indicator]
      _ ≤ _ := by exact_mod_cast ht)
  have he : (fun x => ENNReal.ofReal (f x)) = B.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [f,hx]
  rw [he,lintegral_indicator measurableSet_ball] at h
  exact four_lt_ball.not_ge (by simpa [B] using h)

def EvenGrid (L : Submodule ℤ (Space 8)) : Prop :=
  ∀ x ∈ L, ∃ m : ℕ, ‖x‖^2 = 2*m

theorem EvenGrid.small (he : EvenGrid L) (hx : x ∈ L) (hn : x ≠ 0)
    (hlt : ‖x‖ < 2) : ‖x‖^2 = 2 := by
  obtain ⟨m,hm⟩ := he x hx
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have hm' : (m:ℝ) < 2 := by nlinarith
  have hm'' : (0:ℝ) < m := by nlinarith
  have hu : m = 1 := by
    have : m < 2 := by exact_mod_cast hm'
    have : 0 < m := by exact_mod_cast hm''
    omega
  simpa [hu] using hm

theorem four_vector [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (he : EvenGrid L) :
    ∃ u ∈ L, ‖u‖ ^ 2 = 4 := by
  obtain ⟨x,s,hs,hv⟩ := four_points hc
  let g : Fin 4 → s := fun i => s.equivFin.symm ⟨i.val,by omega⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h := s.equivFin.symm.injective hij
    exact Fin.ext (congrArg (@Fin.val s.card) h)
  let b (i : Fin 4) : Space 8 := ((g i).val : Space 8)
  have hb (i) : b i ∈ L := (g i).val.property
  have h (i j : Fin 4) (hne : i ≠ j) : ‖b i - b j‖^2 = 2 := by
    apply he.small (L.sub_mem (hb i) (hb j))
    · exact sub_ne_zero.mpr fun e => hne (hg (Subtype.ext (Subtype.ext e)))
    · rw [← add_sub_add_right_eq_sub (b i) (b j) x]
      exact (norm_sub_le _ _).trans_lt ((add_lt_add (hv _ (g i).property)
        (hv _ (g j).property)).trans_eq (by norm_num))
  refine ⟨b 0 - b 1 + (b 2 - b 3),L.add_mem (L.sub_mem (hb 0) (hb 1))
    (L.sub_mem (hb 2) (hb 3)),?_⟩
  have h12 := h 1 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h02 := h 0 2 (by decide)
  have h13 := h 1 3 (by decide)
  rw [norm_add_sq_real, h 0 1 (by decide), h 2 3 (by decide),inner_sub_left,
    inner_sub_right,inner_sub_right]
  rw [norm_sub_sq_real] at h12 h03 h02 h13
  linarith


#print axioms four_points
#print axioms EvenGrid.small
#print axioms four_vector
end Sharpness.Packing.Frame
