import GeoVolume

/-! A small dilation restores contact lengths at a controlled cost. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Strain
variable {L T δ : ℝ} {c y z : Space d}

variable {S : Op d} {t : ℝ}

theorem choose_step (hr : 0 < r) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ r ≤ (1-t)*(r+δ) := by
  let t := min (1/2) (δ / (r+δ))
  have hh : t*(r+δ) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨t,by unfold t;positivity,min_le_left _ _,by linarith⟩

theorem choose_scale (n : ℕ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ k : ℝ, 1 < k ∧ 0 < k^n * (1-(t/2)^2/2) ∧ k^n * (1-(t/2)^2/2) < 1 := by
  let A := 1-(t/2)^2/2
  have hp : 0 < A := by unfold A;nlinarith
  have hl : A < 1 := by unfold A;nlinarith
  have hh : Tendsto (fun k : ℝ => k^n*A) (𝓝[>] 1) (𝓝 A) := by
    simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1)).pow n).mul
      (tendsto_const_nhds (x:=A)) |>.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 1))
  have hx : ∀ᶠ k in 𝓝[>] (1:ℝ), 1 < k := self_mem_nhdsWithin
  obtain ⟨k,hk,hk'⟩ := (hx.and (hh.eventually (gt_mem_nhds hl))).exists
  exact ⟨k,hk,mul_pos (pow_pos (by linarith) _) hp,hk'⟩

theorem choose_size (hr : 0 < r) (ht : 0 < t) {k : ℝ} (hk : 1 < k) :
    ∃ η : ℝ, 0 < η ∧ r^2 ≤ k^2 * (r^2 - 2*t*η) := by
  have hk0 : 0 < k := by linarith
  have hpos : 0 < k^2*r^2 - r^2 := by
    nlinarith only [mul_pos (show 0 < k^2-1 by nlinarith) (sq_pos_of_pos hr)]
  let η := (k^2*r^2 - r^2)/(k^2*2*t)
  have he : η * (k^2*2*t) = k^2*r^2 - r^2 := div_mul_cancel₀ _ (by positivity)
  exact ⟨η,div_pos hpos (by positivity),by linarith⟩

#print axioms choose_scale
#print axioms choose_size
end Strain
end Sharpness.Packing
