import HorSeriesLimit

/-! Spectral tests commute with translations and orthogonal images for a radial spectrum. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

theorem phase_swap (x y : Space d) : phase x y = phase y x := by
  rw [phase,phase,real_inner_comm]

theorem phase_unit (x y : Space d) : ‖phase x y‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem ft_integral (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    ft φ x = ∫ w, phase w x * φ w := by
  rw [ft,SchwartzMap.fourier_coe,Real.fourier_eq']
  simp only [smul_eq_mul,phase]

theorem phase_smooth (x : Space d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w => phase w x) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun w : Space d => -2*π*⟪w,x⟫) :=
    contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_const)
  exact ((Complex.ofRealCLM.contDiff.comp h).mul (contDiff_const (c:=Complex.I))).cexp

theorem frame_test (φ : 𝓢(Space d,ℂ)) (hφ : HasCompactSupport φ) (O : Orth d) (c : Space d) :
    ∃ ψ : 𝓢(Space d,ℂ), HasCompactSupport ψ ∧ (∀ w ∈ tsupport ψ, O w ∈ tsupport φ) ∧
      ψ 0 = φ 0 ∧ ∀ x, ft ψ x = ft φ (shift O c x) := by
  let g (w : Space d) := phase w (-c) * φ (O w)
  have hc : HasCompactSupport g := (hφ.comp_homeomorph O.toHomeomorph).mul_left
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) g := by
    exact (phase_smooth (-c)).mul ((φ.smooth _).comp O.toContinuousLinearEquiv.contDiff)
  refine ⟨hc.toSchwartzMap hs,hc,fun w hw => ?_,?_,fun x => ?_⟩
  · exact tsupport_comp_subset_preimage φ O.continuous
      (tsupport_mul_subset_right (f:=fun w => phase w (-c)) (g:=fun w => φ (O w)) hw)
  · change g 0 = _
    simp [g,phase]
  · rw [ft_integral,ft_integral,← O.measurePreserving.integral_comp
      O.toHomeomorph.measurableEmbedding (fun w => phase w (shift O c x) * φ w)]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    change phase w x * g w = phase (O w) (O (x-c)) * φ (O w)
    have he : phase (O w) (O (x-c)) = phase w (x-c) := by
      rw [phase,phase,O.inner_map_map]
    unfold g
    rw [he,sub_eq_add_neg,phase_add_right,mul_assoc]

theorem Spectral.move_frame {h : Space d → ℂ} (hs : Spectral h X) (hh : Function.IsRadial h)
    (O : Orth d) (c : Space d) : Spectral h (move O c X) := by
  intro φ hc hp
  obtain ⟨ψ,hψ,ht,h₀,h'⟩ := frame_test φ hc O c
  have hv := hs ψ hψ (fun w hw => by
    rw [hh (O.norm_map w).symm]
    exact hp _ (ht _ hw))
  rw [series_move,← show (ft ψ : Space d → ℂ) = fun x => ft φ (shift O c x) from funext h',hv,h₀]

#print axioms Spectral.move_frame
end Sharpness.Packing.Horizon
