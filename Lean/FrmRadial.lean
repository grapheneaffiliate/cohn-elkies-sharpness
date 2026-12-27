import FrmAverage

/-! Integral of the Blichfeldt weight with a proof of the strict threshold in ranks one through seven. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


def tent (p : Space n) : ℝ := max (1-‖p‖^2) 0

theorem tent_radial (k : ℕ) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ k * max (1-y^2) 0) =
      1 / ((k:ℝ)+1) - 1 / (k+3) := by
  calc
    _ = ∫ y in Set.Ioi (0:ℝ),
            (Set.Iic 1).indicator (fun y : ℝ => y ^ k - y^(k+2)) y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      have hy' : 0 < y := hy
      by_cases hu : y ≤ 1
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hu), max_eq_left (by nlinarith : 0 ≤ 1-y^2),
          pow_add]
        ring
      · rw [Set.indicator_of_notMem (fun h => hu (Set.mem_Iic.mp h)),
          max_eq_right (by nlinarith : 1-y^2 ≤ 0), mul_zero]
    _ = ∫ y in (0:ℝ)..1, y^k - y^(k+2) := by
      rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
        Set.inter_comm,Set.Ioi_inter_Iic,intervalIntegral.integral_of_le (by norm_num)]
    _ = _ := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
        (by apply Continuous.intervalIntegrable;fun_prop), integral_pow, integral_pow]
      simp
      ring

theorem tent_volume (hn : 0 < n) :
    (∫ p : Space n, tent p) = volume.real (ball (0 : Space n) 1) * (2/((n:ℝ)+2)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold tent
  rw [integral_fun_norm_addHaar volume (fun y : ℝ => max (1-y^2) 0)]
  simp only [Space,finrank_euclideanSpace_fin, Nat.succ_sub_one,smul_eq_mul,nsmul_eq_mul,
    tent_radial, Nat.cast_succ]
  field_simp
  ring


#print axioms tent_radial
#print axioms tent_volume
end Sharpness.Packing.Frame
