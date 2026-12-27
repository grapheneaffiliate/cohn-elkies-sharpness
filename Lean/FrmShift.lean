import FrmBox

/-! Use two translates of the weight to compare the half-width slab to covolume one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


def offset (e : Orientation) (b : Bool) : Space 8 := if b then axis e 0 else 0

def point (e : Orientation) (x : Space 8) (v : L × Bool) : Space 8 :=
  v.1.val + x + offset e v.2

theorem heavy [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (h : k+n = 8) (e : Orientation)
    (hk : 0 < k) (hn : 0 < n) :
    ∃ (x : Space 8) (s : Finset (L × Bool)),
      (∀ v ∈ s, box h e (point e x v) ∈ slab k) ∧
        1 < ∑ v ∈ s, (1 - ‖rest h e (point e x v)‖^2) := by
  classical
  by_contra! ht
  let f := test h e
  let g (x : Space 8) := f x + f (x+axis e 0)
  have hm : Measurable f := test_meas h e
  have hm' : Measurable g := hm.add (hm.comp (measurable_id.add_const _))
  have hn' (x) : 0 ≤ g x := add_nonneg (test_nonneg h e _) (test_nonneg h e _)
  have hsum (x : Space 8) (t : Finset L) : ∑ v ∈ t, g (v.val+x) ≤ 1 := by
    let u := t ×ˢ (univ : Finset Bool)
    let s := u.filter (fun v => 0 < f (point e x v))
    have hs (v) (hv : v ∈ s) : box h e (point e x v) ∈ slab k := by
      have hf := (mem_filter.mp hv).2
      by_contra hbad
      simp [f,test,sample,hbad] at hf
    calc
      _ = ∑ v ∈ u, f (point e x v) := by
        rw [sum_product]
        simp [g,point,offset,add_comm]
      _ = ∑ v ∈ s, f (point e x v) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro v hv hvs
        have hh : ¬0 < f (point e x v) := fun he => hvs (mem_filter.mpr ⟨hv,he⟩)
        exact le_antisymm (not_lt.mp hh) (test_nonneg _ _ _)
      _ = ∑ v ∈ s, (1 - ‖rest h e (point e x v)‖^2) := by
        apply sum_congr rfl
        intro v hv
        have hf := (mem_filter.mp hv).2
        simp only [f,test,sample,Set.indicator_of_mem (hs v hv),tent] at hf ⊢
        apply max_eq_left
        by_contra! hlt
        rw [max_eq_right hlt.le] at hf
        exact lt_irrefl _ hf
      _ ≤ _ := ht x s hs
  have ha := average hc hm' hn' 1 hsum
  have he : (fun x => ENNReal.ofReal (g x)) = fun x => ENNReal.ofReal (f x) +
      ENNReal.ofReal (f (x+axis e 0)) := by
    funext x
    exact ENNReal.ofReal_add (test_nonneg _ _ _) (test_nonneg _ _ _)
  rw [he,lintegral_add_left hm.ennreal_ofReal,
    (measurePreserving_add_right volume (axis e 0)).lintegral_comp hm.ennreal_ofReal,
    ENNReal.ofReal_one] at ha
  unfold f at ha
  rw [mass h e hk,ENNReal.add_halves] at ha
  exact (tent_lintegral hn (by omega : n ≤ 7)).not_ge ha


#print axioms heavy
end Sharpness.Packing.Frame
