import GeoGap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The contact contribution at an interior center is locally minimized there. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

def contacts (r : ℝ) (s : Finset (Space d)) (x : Space d) :=
  s.filter (fun y => dist x y = r)

theorem mem_contacts {y : Space d} : y ∈ contacts r s x ↔ y ∈ s ∧ dist x y = r :=
  mem_filter

theorem contact_deriv (hr : 0 < r) (hf : IntegrableOptimizer r f)
    {i : Fin d} {m : ℝ} (hm : HasDerivAt (profile f (frame d i)) m r)
    {x y : Space d} (hx : dist x y = r) (v : Space d) :
    HasDerivAt (fun t : ℝ => (f (x+t • v-y)).re) (m/r*⟪x-y,v⟫) 0 := by
  have hn : ‖x-y‖ = r := by rw [← dist_eq_norm,hx]
  have hD : HasDerivAt (fun t : ℝ => x+t • v-y) v 0 := by
    simpa only [one_smul] using! ((((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).sub_const y)
  have hg := hD.norm_sq.sqrt (by simp only [zero_smul,add_zero,hn]; positivity)
  simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero,hn] at hg
  have h₀ : HasDerivAt (profile f (frame d i)) m ‖x+(0:ℝ) • v-y‖ := by
    simpa only [zero_smul,add_zero,hn] using hm
  have h := h₀.comp (0:ℝ) hg
  simp only [Function.comp_def,value hf.radial] at h
  rw [Real.sqrt_sq hr.le] at h
  convert h using 1
  field_simp

theorem peak_le (hr : 0 < r) (hf : IntegrableOptimizer r f) (v : Space d) :
    (f v).re ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv,hf.origin]
  exact (hf.strict_peak hr hv).le

theorem ContactPatch.local_min (hr : 0 < r) (hf : IntegrableOptimizer r f)
    (h : ContactPatch r R a f s) (hx : x ∈ s) (hi : x ∈ ball (0 : Space d) (R-r))
    (v : Space d) :
    IsLocalMin (fun t : ℝ => ∑ y ∈ contacts r s x, (f (x+t • v-y)).re) 0 := by
  classical
  let z := fun t : ℝ => x + t • v
  have hz : Tendsto z (𝓝 0) (𝓝 x) := by
    have hc : Continuous z := by unfold z;fun_prop
    simpa [z] using hc.continuousAt (x:=(0:ℝ)) |>.tendsto
  have hs : contacts r s x ⊆ s.erase x := by
    intro y hy
    obtain ⟨hy',hd⟩ := mem_contacts.mp hy
    exact mem_erase.mpr ⟨fun e => by rw [e,dist_self] at hd; exact hr.ne hd,hy'⟩
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ s.erase x, y ∉ contacts r s x → (f (z t-y)).re ≤ 0 := by
    refine (eventually_all_finset _).mpr ?_
    intro y hy
    by_cases hm : y ∈ contacts r s x
    · exact .of_forall fun _ hn => (hn hm).elim
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    have ht : r < dist x y := lt_of_le_of_ne (h.sep hx hy' hne.symm)
      (fun eq => hm (mem_contacts.mpr ⟨hy',eq.symm⟩))
    filter_upwards [(hz.dist (tendsto_const_nhds (x:=y))).eventually (lt_mem_nhds ht)] with t h'
    exact fun _ => hf.tail _ (by rw [← dist_eq_norm]; exact le_of_lt h')
  have h0 : (∑ y ∈ contacts r s x, (f (x+(0:ℝ) • v-y)).re) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨hne,hy'⟩ := mem_erase.mp (hs hy)
    rw [zero_smul,add_zero,h.zeros _ hx _ hy' hne.symm,Complex.zero_re]
  filter_upwards [he,hz.eventually (isOpen_ball.mem_nhds hi)] with t ht hn
  have hl := h.lower _ hn
  rw [← sum_erase_add _ _ hx] at hl
  have hu := Finset.sum_le_sum_of_subset_of_nonpos (f:=fun y => (f (z t-y)).re) hs ht
  change (∑ y ∈ contacts r s x, (f (x+(0:ℝ) • v-y)).re) ≤
    ∑ y ∈ contacts r s x, (f (z t-y)).re
  rw [h0]
  exact le_trans (by linarith only [hl,peak_le hr hf (z t-x)]) hu

#print axioms contact_deriv
#print axioms ContactPatch.local_min
end Sharpness.Packing
