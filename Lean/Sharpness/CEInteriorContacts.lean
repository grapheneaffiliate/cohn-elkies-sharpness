import Sharpness.CEQuiet

/-! Every nonzero direction at an interior center points towards a contact. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter
open scoped RealInnerProductSpace Topology
namespace Sharpness.Packing

theorem inward_contact {d : ℕ} {r R : ℝ} {f : Space d → ℂ}
    (hr : 0 < r) (hf : IntegrableOptimizer r f) (hpeak : ∀ x, x ≠ 0 → (f x).re < 1)
    {s : Finset (Space d)} (hs : Separated r (s : Set (Space d)))
    (hp : ∀ z ∈ ball (0 : Space d) (R-r), 1 ≤ ∑ x ∈ s, (f (z-x)).re)
    {x : Space d} (hx : x ∈ s) (hi : x ∈ ball (0 : Space d) (R-r))
    {v : Space d} (hv : v ≠ 0) :
    ∃ y ∈ s, dist x y = r ∧ 0 < ⟪v, y-x⟫ := by
  classical
  by_contra! h
  let z : ℝ → Space d := fun t => x + t • v
  have hz : Tendsto z (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous z := by unfold z; fun_prop
    simpa [z] using (hc.continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ s.erase x, r ≤ ‖z t-y‖ := by
    refine (eventually_all_finset _).mpr ?_
    intro y hy
    obtain ⟨hne,hys⟩ := Finset.mem_erase.mp hy
    rcases (hs hx hys hne.symm).eq_or_lt with hc | hfar
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have hneg := mul_nonpos_of_nonneg_of_nonpos ht'.le (h y hys hc.symm)
      have hnorm : ‖y-x‖ = r := by rw [← dist_eq_norm,dist_comm,hc]
      apply (sq_le_sq₀ hr.le (norm_nonneg _)).mp
      rw [show z t - y = t • v - (y-x) by unfold z; abel,
        norm_sub_sq_real,real_inner_smul_left,hnorm]
      linarith only [hneg,sq_nonneg ‖t • v‖]
    · filter_upwards [(hz.dist (tendsto_const_nhds (x:=y))).eventually
        (lt_mem_nhds hfar)] with t ht
      rw [← dist_eq_norm]
      exact le_of_lt ht
  obtain ⟨t,ht,hin,hsep⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((hz.eventually (isOpen_ball.mem_nhds hi)).and he)).exists
  have htail : (∑ y ∈ s.erase x, (f (z t-y)).re) ≤ 0 :=
    Finset.sum_nonpos fun y hy => hf.tail _ (hsep y hy)
  have hne : z t - x ≠ 0 := by
    rw [show z t - x = t • v by unfold z; abel]
    exact smul_ne_zero ht.ne' hv
  have hsum := hp (z t) hin
  rw [← Finset.sum_erase_add _ _ hx] at hsum
  linarith only [hsum,htail,hpeak _ hne]

#print axioms inward_contact
end Sharpness.Packing
