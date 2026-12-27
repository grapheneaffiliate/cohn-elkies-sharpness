import Sharpness.CESaturated

/-!
# Simultaneous limit of saturated finite windows

Use one ultrafilter for all windows and all spatial probes. Every convergent
choice of eventual centers contributes its limit to the same set. Closed
balls retain the non-strict covering inequality in the limit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter Metric
open scoped Topology
noncomputable section
namespace Sharpness.Packing

private theorem net_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (u : Ultrafilter ℕ) (x : ℕ → X) (hx : ∀ m, x m ∈ K) :
    ∃ z ∈ K, Tendsto x (u : Filter ℕ) (𝓝 z) := by
  exact hk.ultrafilter_le_nhds' (Ultrafilter.map x u)
    (show ∀ᶠ m in (u : Filter ℕ), x m ∈ K from Eventually.of_forall hx)

theorem net_limit {d : ℕ} {r : ℝ} (hr : 0 < r) (R : ℕ → ℝ) (N : ℕ → ℕ)
    (hR : ∀ i, 0 < R i)
    (h : ∀ m : ℕ, ∃ s : Finset (Space d),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      (∀ z ∈ ball (0 : Space d) (m : ℝ), ∃ x ∈ s, dist z x < r) ∧
      ∀ i ≤ m, ∃ p : Fin (N i) → Space d, Function.Injective p ∧
        ∀ a, p a ∈ s ∧ p a ∈ ball 0 (R i)) :
    ∃ S : Set (Space d), Separated r S ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Persistent r (x-y)) ∧
      (∀ z : Space d, ∃ x ∈ S, dist z x ≤ r) ∧
      ∃ p : ∀ i, Fin (N i) → Space d,
        (∀ i, p i ∈ Windows d (N i) r (R i)) ∧ ∀ i j, p i j ∈ S := by
  classical
  choose s hs using h
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let S : Set (Space d) := {z | ∃ x : ℕ → Space d,
    (∀ᶠ m in (u : Filter ℕ), x m ∈ s m) ∧ Tendsto x (u : Filter ℕ) (𝓝 z)}
  have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y) := by
    rintro x ⟨X,hX,tX⟩ y ⟨Y,hY,tY⟩ hn
    have ht := tX.sub tY
    have ha : ∀ᶠ m in (u : Filter ℕ),
        r ≤ dist (X m) (Y m) ∧ Persistent r (X m - Y m) := by
      filter_upwards [hX,hY,ht.eventually_ne (sub_ne_zero.mpr hn)] with m hx hy hne
      exact (hs m).1 _ hx _ hy (sub_ne_zero.mp hne)
    refine ⟨ge_of_tendsto (tX.dist tY) (ha.mono fun _ a => a.1),?_⟩
    intro U ho hx
    obtain ⟨m,hm,hm'⟩ := (ha.and (ht.eventually (ho.eventually_mem hx))).exists
    exact hm.2 U ho hm'
  refine ⟨S,fun _ hx _ hy hn => (hpair _ hx _ hy hn).1,
    fun _ hx _ hy hn => (hpair _ hx _ hy hn).2,?_,?_⟩
  · intro z
    have hprobe (m : ℕ) : ∃ x ∈ closedBall z r,
        z ∈ ball (0 : Space d) (m : ℝ) → x ∈ s m := by
      by_cases hz : z ∈ ball (0 : Space d) (m : ℝ)
      · obtain ⟨x,hx,hd⟩ := (hs m).2.1 z hz
        exact ⟨x,mem_closedBall.mpr (by rw [dist_comm]; exact hd.le),fun _ => hx⟩
      · exact ⟨z,mem_closedBall_self hr.le,fun ha => (hz ha).elim⟩
    choose x hx using hprobe
    obtain ⟨a,ha,ht⟩ := net_compact (isCompact_closedBall z r) u x (fun m => (hx m).1)
    have hz : ∀ᶠ m : ℕ in atTop, z ∈ ball (0 : Space d) (m : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (dist z 0))
    refine ⟨a,⟨x,(hz.filter_mono hu).mono (fun m hm => (hx m).2 hm),ht⟩,?_⟩
    rw [dist_comm]
    exact mem_closedBall.mp ha
  · have hwin (i : ℕ) : ∃ p ∈ Windows d (N i) r (R i), ∀ a, p a ∈ S := by
      have hblock (m : ℕ) : ∃ q : Fin (N i) → Space d,
          (∀ a, q a ∈ closedBall 0 (R i)) ∧
          (i ≤ m → Function.Injective q ∧ ∀ a, q a ∈ s m) := by
        by_cases hm : i ≤ m
        · obtain ⟨q,hq,hb⟩ := (hs m).2.2 i hm
          exact ⟨q,fun a => ball_subset_closedBall (hb a).2,fun _ => ⟨hq,fun a => (hb a).1⟩⟩
        · exact ⟨fun _ => 0,fun _ => mem_closedBall_self (hR i).le,fun ha => (hm ha).elim⟩
      choose q hq using hblock
      have hk := isCompact_pi_infinite (fun _ : Fin (N i) =>
        isCompact_closedBall (0 : Space d) (R i))
      obtain ⟨p,hp,ht⟩ := net_compact hk u q (fun m => (hq m).1)
      have he : ∀ᶠ m in (u : Filter ℕ), i ≤ m := (eventually_ge_atTop i).filter_mono hu
      refine ⟨p,⟨hp,?_⟩,?_⟩
      · intro a b hab
        apply ge_of_tendsto ((tendsto_pi_nhds.mp ht a).dist (tendsto_pi_nhds.mp ht b))
        filter_upwards [he] with m hm
        obtain ⟨hinj,hsq⟩ := (hq m).2 hm
        exact ((hs m).1 _ (hsq a) _ (hsq b) (hinj.ne hab)).1
      · intro a
        exact ⟨fun m => q m a,he.mono (fun m hm => ((hq m).2 hm).2 a),
          tendsto_pi_nhds.mp ht a⟩
    choose p hp using hwin
    exact ⟨p,fun i => (hp i).1,fun i => (hp i).2⟩

#print axioms net_limit
end Sharpness.Packing
