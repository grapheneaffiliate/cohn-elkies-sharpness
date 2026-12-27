import HorAverage

/-! Simultaneous exact limiting configuration for all compact spectral tests. -/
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

variable {φ : 𝓢(Space d,ℂ)}
open scoped ComplexConjugate

open HalfMass
variable {g : 𝓢(Space d,ℂ)} {G : Growing d r f}

theorem Growing.select (G : Growing d r f) (hd : 0 < d) (hr : 0 < r)
    (hf : IntegrableOptimizer r f) (ha : ApproxOptimizer r f)
    (t : Finset (Test f)) (M : ℝ) (he : 0 < ε) :
    ∃ X : Set (Space d), Solid r f X (ball 0 M) ∧
      ∀ T ∈ t, dist (series X (ft T.φ)) (T.φ 0) < ε := by
  have ht := (eventually_all_finset t).mpr
    (fun T _ => G.tail hr T.φ (half_pos he))
  obtain ⟨n,hn,h₁,y,hy,h₂⟩ := ((G.large.eventually (eventually_ge_atTop (2*(r+M)))).and
    (ht.and (G.common hd hr hf ha t (half_pos he)))).exists
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  refine ⟨move O y (G.s n:Set (Space d)),?_,fun T hT => ?_⟩
  · have hs := solid_patch hf (G.patch n).choose_spec
    exact (hs.mono (window_ball (by linarith [mem_ball.mp hy]))).move_ball hf.radial O
  · rw [series_move,series_finite]
    refine (dist_triangle _ (∫ x in ball (0:Space d) (G.padded n), ft T.φ (x-y)) _).trans_lt ?_
    have hx := h₂ _ hT
    have hv := h₁ T hT y hy
    rw [dist_eq_norm]
    exact (add_lt_add_of_lt_of_le hx hv).trans_eq (add_halves _)

theorem solid_spectral (hd : 0 < d) (hr : 0 < r)
    (hf : IntegrableOptimizer r f) (ha : ApproxOptimizer r f) (hc : ContactFamily r f) :
    ∃ X : Set (Space d), Solid r f X Set.univ ∧ Spectral (𝓕 f) X := by
  classical
  obtain ⟨G⟩ := growing hr hc
  let I := Finset (Test f) × ℕ
  let F : Ultrafilter I := Ultrafilter.of atTop
  have hl : (F:Filter I) ≤ atTop := Ultrafilter.of_le _
  let η (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA hT using fun i : I => G.select hd hr hf ha i.1 i.2
    (by unfold η;positivity : 0 < η i.2)
  have hs := limit_solid (F:=F) hr hf.cont (Eventually.of_forall hA) (by
    intro z
    obtain ⟨N,hN⟩ := exists_nat_gt (dist z 0)
    apply hl
    filter_upwards [eventually_ge_atTop ((∅,N):I)] with i hi
    exact mem_ball.mpr (hN.trans_le (Nat.cast_le.mpr hi.2)))
  refine ⟨setLimit F A,hs,fun φ hφ hp => ?_⟩
  let T : Test f := ⟨φ,hφ,hp⟩
  apply tendsto_nhds_unique (series_limit (F:=F) hr (Eventually.of_forall
    (fun i => (hA i).sep)) (ft φ))
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  apply hl
  filter_upwards [eventually_ge_atTop (({T},N):I)] with i hi
  exact (hT i T (hi.1 (mem_singleton_self _))).trans (hN _ hi.2)

#print axioms solid_spectral
end Sharpness.Packing.Horizon
