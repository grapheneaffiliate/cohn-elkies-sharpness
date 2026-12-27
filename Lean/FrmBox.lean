import FrmChart
import FrmThreshold

/-! Compute the mass of a Blichfeldt weight on a slab with one half-width coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


def width (i : Fin k) : ℝ := if i.val = 0 then 1/2 else 1

def slab (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi (fun i => Set.Ioo 0 (width i))

theorem slab_meas (k : ℕ) : MeasurableSet (slab k) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem slab_mass (hk : 0 < k) : volume (slab k) = 1 / 2 := by
  unfold slab
  rw [volume_pi,Measure.pi_pi]
  let i : Fin k := ⟨0,hk⟩
  rw [prod_eq_single i]
  · simp [width,i,Real.volume_Ioo]
  · intro j _ hji
    have hj : j.val ≠ 0 := fun e => hji (Fin.ext e)
    simp [width,hj,Real.volume_Ioo]
  · simp

def sample (z : (Fin k → ℝ) × Space n) : ℝ :=
  (slab k).indicator (fun _ => tent z.2) z.1

theorem sample_meas : Measurable (@sample n k) := by
  have h : MeasurableSet {z : (Fin k → ℝ) × Space n | z.1 ∈ slab k} :=
    (slab_meas k).preimage measurable_fst
  have ht : Measurable (fun z : (Fin k → ℝ) × Space n => tent z.2) := by
    unfold tent; fun_prop
  have he : @sample n k = {z : (Fin k → ℝ) × Space n | z.1 ∈ slab k}.indicator
      (fun z => tent z.2) := by
    funext z
    by_cases hz : z.1 ∈ slab k <;> simp [sample,hz]
  rw [he]
  exact ht.indicator h

def test (h : k+n = 8) (e : Orientation) (x : Space 8) : ℝ :=
  sample (box h e x,rest h e x)

theorem test_meas (h : k+n = 8) (e : Orientation) : Measurable (test h e) :=
  sample_meas.comp (split_measure h e).measurable

theorem test_nonneg (h : k+n = 8) (e : Orientation) (x : Space 8) : 0 ≤ test h e x :=
  Set.indicator_nonneg (fun _ _ => le_max_right _ _) _

theorem mass (h : k+n = 8) (e : Orientation) (hk : 0 < k) :
    (∫⁻ x, ENNReal.ofReal (test h e x)) = (∫⁻ v : Space n, ENNReal.ofReal (tent v)) / 2 := by
  have hm : Measurable (fun z : (Fin k → ℝ) × Space n => ENNReal.ofReal (sample z)) :=
    sample_meas.ennreal_ofReal
  unfold test
  rw [(split_measure h e).lintegral_comp hm,lintegral_prod _ hm.aemeasurable]
  have he : (fun y : Fin k → ℝ => ∫⁻ z : Space n, ENNReal.ofReal (sample (y,z))) =
      (slab k).indicator (fun _ => ∫⁻ v : Space n, ENNReal.ofReal (tent v)) := by
    funext y
    by_cases hy : y ∈ slab k <;> simp [sample,hy]
  rw [he,lintegral_indicator_const (slab_meas k),slab_mass hk,mul_one_div]


#print axioms slab_meas
#print axioms slab_mass
#print axioms sample_meas
#print axioms test_meas
#print axioms test_nonneg
#print axioms mass
end Sharpness.Packing.Frame
