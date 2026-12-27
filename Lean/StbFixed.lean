import StbCenter

/-! One centered model belongs to the local closure of the translates of every sharp set. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

/-- The same orientation works for every size, tolerance and distance from
the origin. The ball in the configuration is centered at an actual point. -/
theorem one_orientation (hd : 3 ≤ d) (hr : 0 < r)
    (hs : Separated r S) (hu : upper S = ENNReal.ofReal (LP d r)) :
    ∃ e : Orth d, ∀ T ε : ℝ, 0 < T → 0 < ε → ∀ B : ℝ,
      ∃ x ∈ S, B < ‖x‖ ∧ Close T ε (copy r e) (viewed x S) := by
  choose x g hx using centered_sequence hd hr hs hu
  obtain ⟨e,n,hn,hg⟩ := orth_compact g
  have hn' : Tendsto (fun i => (n i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop
  have hz : Tendsto (fun i => 1/((n i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn.tendsto_atTop
  refine ⟨e,?_⟩
  intro T ε hT he B
  have hgc := hg.eventually (ball_mem_nhds _ (show 0 < (ε/2)/(T+ε) by positivity))
  obtain ⟨i,hi,hi''⟩ := ((hgc.and (hz.eventually (gt_mem_nhds (half_pos he)))).and
    (hn'.eventually (eventually_gt_atTop (max B (T+ε))))).exists
  obtain ⟨hB,hR⟩ := max_lt_iff.mp hi''
  obtain ⟨hx',hfar,hc⟩ := hx (n i)
  have hg' : dist (op e) (op (g (n i))) < ε/2/(T+ε) := by
    rw [dist_comm]
    exact hi.1
  exact ⟨x (n i),hx',hB.trans hfar,compose_close he (orient_close (by positivity) hg')
    (hc.mono (by linarith) hi.2.le)⟩

theorem model_in_hull (hd : 3 ≤ d) (hr : 0 < r)
    (hs : Separated r S) (hu : upper S = ENNReal.ofReal (LP d r)) :
    (d = 8 ∨ d = 24) ∧ ∃ (Y : Config d r) (x : ℕ → Space d),
      Shape r Y.pts ∧ 0 ∈ Y.pts ∧ (∀ i, x i ∈ S) ∧
      Tendsto (fun i => ‖x i‖) atTop atTop ∧
      Tendsto (fun i => shift (x i) (⟨S,hs⟩ : Config d r)) atTop (𝓝 Y) := by
  have h := (eight_and_twenty_four d hd r hr).mp (Repeats.sharp (by omega) hr hs hu)
  obtain ⟨e,he⟩ := one_orientation hd hr hs hu
  have ht := copy_shape r e
  let Y : Config d r := ⟨_,(ht.minimum hr h).1⟩
  choose x hx hfar hc using fun i : ℕ => he ((i:ℝ)+1) (1/((i:ℝ)+1))
    (by positivity) (by positivity) i
  refine ⟨h,Y,x,ht,⟨0,(model d).zero_mem,by simp⟩,hx,
    tendsto_atTop_mono (fun i => (hfar i).le) tendsto_natCast_atTop_atTop,?_⟩
  apply le_nhds_iff.mpr
  intro O hY ho
  obtain ⟨R,ε,_,hε,hO⟩ := open_iff.mp ho Y hY
  change ∀ᶠ i in atTop, shift (x i) (⟨S,hs⟩ : Config d r) ∈ O
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop R),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with i hi hi'
  exact hO _ ((hc i).mono (by linarith) hi'.le)

#print axioms one_orientation
#print axioms model_in_hull
end Sharpness.Packing.Stability
