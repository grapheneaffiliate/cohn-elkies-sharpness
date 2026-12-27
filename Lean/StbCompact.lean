import StbSpace

/-! Compactness by extracting the points seen on every arbitrarily fine scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}


def limits (p : Ultrafilter (Config d r)) : Set (Space d) :=
  {x | ∀ ε : ℝ, 0 < ε → ∀ᶠ V : Config d r in (p : Filter (Config d r)), ∃ y ∈ V.pts, dist x y < ε}

theorem limits_sep (p : Ultrafilter (Config d r)) : Separated r (limits p) := by
  intro x hx y hy hne
  by_contra! hgap
  let ε := min (dist x y) (r - dist x y) / 3
  have he : 0 < ε := by
    have hp := dist_pos.mpr hne
    have hg := sub_pos.mpr hgap
    unfold ε
    positivity
  have h₁ : 3*ε ≤ dist x y := by unfold ε; linarith [min_le_left (dist x y) (r-dist x y)]
  have h₂ : 3*ε ≤ r-dist x y := by unfold ε; linarith [min_le_right (dist x y) (r-dist x y)]
  obtain ⟨V,⟨x',hx',ha⟩,y',hy',hb⟩ := ((hx ε he).and (hy ε he)).exists
  have hn : x' ≠ y' := by
    rintro rfl
    linarith [dist_triangle_right x y x']
  have hv : r ≤ dist x' y' := V.sep hx' hy' hn
  linarith [dist_triangle x' x y',dist_triangle x y y',dist_comm x' x]

theorem limits_left (p : Ultrafilter (Config d r)) (hr : 0 < r) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ V in (p : Filter (Config d r)), Hits R ε (limits p) V.pts := by
  have hfin := separated_locally_finite hr (limits_sep p)
    (isBounded_ball (x := 0) (r := R))
  have h : ∀ᶠ V in (p : Filter (Config d r)), ∀ x ∈ limits p ∩ ball 0 R,
      ∃ y ∈ V.pts, dist x y < ε := by
    exact (eventually_all_finite hfin).mpr fun x hx => hx.1 ε he
  exact h.mono fun V hv x hx hu => hv x ⟨hx,by simpa [mem_ball] using hu⟩

theorem limits_compact (p : Ultrafilter (Config d r)) {K : Set (Space d)}
    (hc : IsCompact K) (he : 0 < ε) :
    ∀ᶠ V in (p : Filter (Config d r)), ∀ y ∈ K, y ∈ V.pts → ∃ x ∈ limits p, dist y x < ε := by
  apply hc.induction_on (p := fun K => ∀ᶠ V in (p : Filter (Config d r)),
    ∀ y ∈ K, y ∈ V.pts → ∃ x ∈ limits p, dist y x < ε)
  · simp
  · intro A B h hb
    exact hb.mono fun V hv y hy => hv y (h hy)
  · intro A B ha hb
    filter_upwards [ha,hb] with V h₁ h₂
    rintro y (hy|hy)
    · exact h₁ y hy
    · exact h₂ y hy
  intro x _
  by_cases hx : x ∈ limits p
  · exact ⟨ball x ε,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x he),
      Eventually.of_forall fun _ y hy _ => ⟨x,hx,hy⟩⟩
  change ¬ ∀ δ : ℝ, 0 < δ → ∀ᶠ V : Config d r in (p : Filter (Config d r)), ∃ y ∈ V.pts, dist x y < δ at hx
  obtain ⟨δ,hδ,hbad⟩ : ∃ δ : ℝ, 0 < δ ∧
      ¬ ∀ᶠ V : Config d r in (p : Filter (Config d r)), ∃ y ∈ V.pts, dist x y < δ := by
    obtain ⟨δ,hn⟩ := not_forall.mp hx
    exact ⟨δ,not_imp.mp hn⟩
  refine ⟨ball x δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ),?_⟩
  rw [← Ultrafilter.frequently_iff_eventually] at hbad
  exact (not_frequently.mp hbad).mono fun V hv y hy hy' =>
    (hv ⟨y,hy',by rwa [dist_comm]⟩).elim

theorem limits_le (p : Ultrafilter (Config d r)) (hr : 0 < r) :
    (p : Filter (Config d r)) ≤ 𝓝 (⟨limits p,limits_sep p⟩ : Config d r) := by
  apply le_nhds_iff.mpr
  intro O hm ho
  obtain ⟨R,ε,_,he,h⟩ := open_iff.mp ho _ hm
  apply mem_of_superset (inter_mem (limits_left p hr R he)
    (limits_compact p (isCompact_closedBall 0 R) he))
  rintro V ⟨h₁,h₂⟩
  exact h V ⟨h₁,fun x hx hx' => h₂ x (by simpa [mem_closedBall] using hx'.le) hx⟩

instance [h : Fact (0 < r)] : CompactSpace (Config d r) where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr
    fun p _ => ⟨_,Set.mem_univ _,limits_le p h.out⟩

#print axioms limits_sep
#print axioms limits_left
#print axioms limits_compact
#print axioms limits_le
end Sharpness.Packing.Stability
