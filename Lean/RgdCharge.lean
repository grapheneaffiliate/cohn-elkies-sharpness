import RgdPair

/-! Charge each disjoint pair to the deficit before averaging or taking any limits. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem pair_charge (hd : 0 < d) (hr : 0 < r) (hf : StrictTest r f)
    (hT : 0 < T) (hc : 0 < c) : Charged (Separated r) (BadPair f T c) := by
  refine ⟨2*T,c,by positivity,hc,fun ε hε => ?_⟩
  have hp := volume_padding d r hr (show 0 < 1 + ε/2 by positivity)
    (show 1 + ε/2 < 1+ε by linarith)
  filter_upwards [window_estimate hd hf.feasible (positive_energy hf.feasible) (ε/2) (by positivity),
    hp,eventually_gt_atTop (2*T)] with R hwin hpad hR
  intro X hs t ht hb hbad
  obtain ⟨s,he,hn⟩ := count_finite hr hs R
  have hw := hwin s (fun _ hx => (he.subset hx).2)
  rw [hf.origin,hf.unit,one_mul,one_mul,mul_one] at hw
  rw [← hn]
  apply le_trans _ (hw.trans hpad.le)
  apply add_le_add_right
  apply pair_loss hf hc (fun _ hx _ hy hxy => hs (he.subset hx).1 (he.subset hy).1 hxy) ht
  intro z hz
  obtain ⟨x,hx,y,hy,hx',hy',h⟩ := hbad z hz
  have hm (w : Space d) (h1 : w ∈ viewed z X) (h2 : ‖w‖ < T) : w+z ∈ s := by
    apply he.symm.subset
    exact ⟨h1,by rw [mem_ball,dist_zero_right]; linarith [norm_add_le w z,hb z hz]⟩
  exact ⟨x+z,hm x hx hx',y+z,hm y hy hy',by rwa [add_sub_cancel_right],
    by rwa [add_sub_add_right_eq_sub]⟩

theorem StrictTest.even (hf : StrictTest r f) (hs : Separated r S)
    (h : ∀ m n : ℕ, ¬BadPair f (m+1) (1/(n+1)) S) :
    SquaredGrid 2 S := by
  intro x hx y hy hxy
  have hh : r ≤ ‖x-y‖ := by rw [← dist_eq_norm]; exact hs hx hy hxy
  rw [dist_eq_norm]
  apply hf.grid _ hh
  refine Complex.ext ?_ (hf.feasible.real _)
  rw [Complex.zero_re]
  apply (hf.feasible.tail _ hh).antisymm
  by_contra! hn
  obtain ⟨m,hm⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (neg_pos.mpr hn)
  obtain ⟨hx',hy'⟩ := max_lt_iff.mp hm
  exact h m n ⟨x,hx,y,hy,by linarith,by linarith,by linarith⟩

theorem even_repeats (hd : 0 < d) (hr : 0 < r) (hf : StrictTest r f)
    (hs : Separated r S) (hp : Repeats S) (hu : upper S = 1) : SquaredGrid 2 S :=
  hf.even hs fun _ _ => (pair_charge hd hr hf (by positivity) (by positivity)).absent hr hs hp hu hs


#print axioms pair_charge
#print axioms StrictTest.even
#print axioms even_repeats
end Sharpness.Packing.Rigidity
