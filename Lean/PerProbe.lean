import PerMotif

/-! Testing a periodic witness at a single reciprocal frequency. -/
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

theorem test_at (h : Continuous g) (hp : 0 < (g w).re) (hr : 0 < r) :
    ∃ φ : 𝓢(Space d,ℂ), HasCompactSupport φ ∧ (∀ x ∈ tsupport φ, 0 < (g x).re) ∧
      φ w = 1 ∧ ∀ x, r ≤ dist x w → φ x = 0 := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp
    (h.re.continuousAt.eventually (lt_mem_nhds hp))
  let q := min r (R/2)
  have hq : 0 < q := lt_min hr (half_pos hR)
  obtain ⟨u,_,_,_,hu,hv⟩ := HalfMass.bump_exists (Space d) hq
  let v (x : Space d) := u (x-w)
  have hz (x : Space d) (hx : q ≤ dist x w) : v x = 0 := hv _ (by rwa [← dist_eq_norm])
  have hsub : tsupport v ⊆ closedBall w q := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    exact mem_closedBall.mpr (le_of_not_ge fun he => hx (hz _ he))
  have hc : HasCompactSupport v := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hsub
  have hd : ContDiff ℝ (↑(⊤:ℕ∞)) v := (u.smooth _).comp (contDiff_id.sub contDiff_const)
  refine ⟨hc.toSchwartzMap hd,hc,fun x hx => hb (mem_ball.mpr ?_),?_,fun x hx =>
    hz _ (le_trans (min_le_left _ _) hx)⟩
  · exact (mem_closedBall.mp (hsub hx)).trans_lt
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR))
  change u (w-w) = 1
  rwa [sub_self]

theorem ft_reversal (φ : 𝓢(Space d,ℂ)) (x : Space d) : ft (ft φ) x = φ (-x) := by
  have h : 𝓕⁻ (ft φ) = φ := FourierPair.fourierInv_fourier_eq φ
  have he := congrArg (fun g : 𝓢(Space d,ℂ) => g (-x)) h
  change (𝓕⁻ (ft φ)) (-x) = φ (-x) at he
  rwa [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_neg,
    ← SchwartzMap.fourier_coe] at he

theorem Reps.series_eq (h : Reps L X s) (hs : Summable (fun x : X => g x)) :
    series X g = ∑ p ∈ s, ∑' u : L, g ((u:Space d)+p) := by
  obtain ⟨e,he⟩ := h.param
  have hc : Summable (fun t : s × L => g (e t)) := hs.comp_injective e.injective
  rw [series,← e.tsum_eq (fun x : X => g x),
    hc.tsum_prod,tsum_fintype,← sum_attach s
      (fun p => ∑' u : L, g ((u:Space d)+p))]
  simp only [he,attach_eq_univ]

#print axioms test_at
#print axioms Reps.series_eq
end Sharpness.Packing.Periodic
