import FrmNewAxis

/-! Choose the parity of the half-integer coset by orienting one coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


variable {e : Orientation}

theorem shifted [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (he : EvenGrid L) (hi : IntegralHull L)
    (hf : PartialFrame L e 8) :
    ∃ y ∈ L, ∀ i, ∃ m : ℤ, e y i = (m:ℝ) + 1/2 := by
  obtain ⟨y,hy,hny⟩ : ∃ y ∈ L, ¬ ∃ m : ℤ, ⟪axis e 0,y⟫ = m := by
    by_contra h
    apply he.not_unit (axis_norm e 0)
    exact (self_dual_of_integral L hi hc _).mpr fun y hy =>
      Classical.byContradiction fun hn => h ⟨y,hy,hn⟩
  obtain ⟨m,hm⟩ := hf.dot hi (Or.inl hy) (i := 0) hf.pos
  let l : ℤ := m / 2
  have hm' : m = 2*l+1 := by
    have h : m ≠ 2*l := by
      intro heq
      apply hny
      refine ⟨l,?_⟩
      rw [heq,Int.cast_mul,Int.cast_ofNat] at hm
      linarith
    dsimp [l] at h ⊢
    omega
  rw [hm',Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat] at hm
  refine ⟨y,hy,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hf.dot hi (Or.inl hy) i.isLt
  refine ⟨a-l-1,?_⟩
  rw [← coord,Int.cast_sub,Int.cast_one,Int.cast_sub]
  linarith

def half : Space 8 := WithLp.toLp 2 (fun _ => (1/2:ℝ))

theorem half_choice (hf : PartialFrame L e 8) (hy : y ∈ L)
    (hm : ∀ i, ∃ m : ℤ, e y i = (m:ℝ)+1/2) :
    e.symm half ∈ L ∨ e.symm half - axis e 0 ∈ L := by
  choose m hm using hm
  let M : ℤ := ∑ i, m i
  let z := ∑ i, m i • (axis e i + axis e 0)
  have hz : z ∈ L := L.sum_mem (fun i _ => L.smul_mem _ (hf.mem i i.isLt))
  have eq : y - z = e.symm half - M • axis e 0 := by
    apply e.injective
    ext i
    rw [map_sub,map_sub,e.apply_symm_apply]
    simp only [PiLp.sub_apply,hm,← coord e i z,← coord e i (M • axis e 0)]
    unfold z M
    rw [inner_sum,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,Int.cast_sum,
      Finset.sum_mul]
    simp only [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,inner_add_right,
      axis_pair,mul_add,sum_add_distrib]
    change _ = 1/2 - _
    simp [mul_ite]
  let l := M / 2
  have ha := L.add_mem (L.sub_mem hy hz) (L.smul_mem l hf.double)
  rw [eq] at ha
  have h : M = 2*l ∨ M = 2*l+1 := by unfold l;omega
  rcases h with h|h
  · left
    rw [h] at ha
    convert ha using 1
    module
  · right
    rw [h] at ha
    convert ha using 1
    module


#print axioms shifted
#print axioms half_choice
end Sharpness.Packing.Frame
