import FitMaximum

/-! A point of large displacement forces a large sum in an interior ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}
variable {w : Space d → Space d} {a M : ℝ}

def mass (t : Finset (Space d)) (w : Space d → Space d) :=
  ∑ x ∈ t, ‖w x‖^2

theorem mass_nonneg (t : Finset (Space d)) (w : Space d → Space d) : 0 ≤ mass t w :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_mono {t : Finset (Space d)} (h : t ⊆ s) (w : Space d → Space d) :
    mass t w ≤ mass s w :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem Harmonic.project {r : ℝ} (h : Harmonic r s w c R) (v : Space d) :
    Harmonic r s (fun x => ⟪v,w x⟫) c R := by
  intro x hx
  have h₁ := h x hx
  unfold HarmonicAt at h₁ ⊢
  simp only [← inner_sub_right,← _root_.inner_sum,h₁,inner_zero_right]

theorem project_unit (p : Space d) (hp : 0 < ‖p‖) :
    ∃ v : Space d, ⟪v,p⟫ = ‖p‖ ∧ ∀ z, ⟪v,z⟫ ≤ ‖z‖ := by
  let v := ‖p‖⁻¹ • p
  have h : ‖v‖ = 1 := by
    rw [show v = ‖p‖⁻¹ • p by rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ hp.ne']
  refine ⟨v,?_,fun z => ?_⟩
  · unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  · exact (abs_le.mp (abs_real_inner_le_norm v z)).2.trans_eq (by rw [h,one_mul])

theorem force_mass (g : Good P s p R) (h : Harmonic P.r s w p R) (hR : 2*P.r ≤ R)
    (hp : p ∈ s) (ha : 0 < a) (hm : a ≤ ‖w p‖) (hu : ∀ x ∈ window s p R, ‖w x‖ ≤ M) :
    (a/2)^d * (a/2)^2 * R^d ≤
      (Support.diameter P d (8*M))^d * mass (window s p R) w := by
  classical
  obtain ⟨v,he,hv⟩ := project_unit _ (ha.trans_le hm)
  let u (x : Space d) := ⟪v,w x⟫
  let I := (window s p (R/2)).filter (fun x => a/2 ≤ u x)
  have h₁ : (a/2 * R)^d ≤ (I.card : ℝ) * (Support.diameter P d (8*M))^d :=
    Support.many g (h.project v) hR hp ha (by unfold u;rwa [he]) (fun x hx => (hv _).trans (hu _ hx))
  have hR' : 0 < R := by linarith [P.hr]
  have hM := (ha.trans_le hm).trans_le (hu _ (by simp [in_window,hp,hR']))
  have hD := Support.pos P d (by positivity : 0 < 8*M)
  have h₂ : (I.card : ℝ)*(a/2)^2 ≤ mass (window s p R) w := by
    have hsub : I ⊆ window s p R := (filter_subset _ _).trans
      (window_mono (by rw [dist_self];linarith))
    apply le_trans _ (mass_mono hsub w)
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => pow_le_pow_left₀ (half_pos ha).le
      ((mem_filter.mp hx).2.trans (hv _)) 2
  rw [mul_pow] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (a/2)),
    mul_le_mul_of_nonneg_left h₂ (pow_pos hD d).le]

#print axioms force_mass
end Sharpness.Packing.Rigid
