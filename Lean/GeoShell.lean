import GeoCombine

/-! Shift the strictly negative interval outwards by a finite covering. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Boundary
variable {δ B : ℝ} {t : Finset (Space d)}


def shell (d : ℕ) (b c : ℝ) : Set (Space d) := {x | b ≤ ‖x‖ ∧ ‖x‖ ≤ c}

theorem compact_shell (d : ℕ) (b c : ℝ) : IsCompact (shell d b c) := by
  have h : shell d b c = closedBall (0 : Space d) c ∩ {x | b ≤ ‖x‖} := by
    ext x
    simp [shell,and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem normalize {b c : ℝ} {F : Space d → ℝ} (hg : Good r f F)
    (h : ∀ x ∈ shell d b c, F x < 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ shell d b c, K * F x ≤ -1 := by
  by_cases hn : (shell d b c).Nonempty
  · obtain ⟨z,hz,hm⟩ := (compact_shell d b c).exists_isMaxOn hn hg.1.continuousOn
    have h' := neg_pos.mpr (h z hz)
    refine ⟨(-F z)⁻¹,inv_pos.mpr h',?_⟩
    intro x hx
    rw [inv_mul_le_iff₀ h']
    simpa using hm hx
  · exact ⟨1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem shell_neg (hr : 0 < r) (hf : IntegrableOptimizer r f) {c b : ℝ}
    (hc : 0 < c) (h : ∀ x : Space d, r < ‖x‖ → ‖x‖ < r+c → (f x).re < 0)
    (hb : r+c ≤ b) :
    ∃ H : Space d → ℝ, Good r f H ∧ (∀ x, b ≤ ‖x‖ → H x ≤ 0) ∧
      ∀ x ∈ shell d b (b+c/2), H x ≤ -1 := by
  let V := {v : Space d // ‖v‖ ≤ b-r}
  let U := fun v : V => {x : Space d | (f (x+v.val)).re < 0}
  have ho (v : V) : IsOpen (U v) :=
    isOpen_lt (hf.cont.re.comp (continuous_id.add continuous_const)) continuous_const
  have hu : shell d b (b+c/2) ⊆ ⋃ v, U v := by
    intro x hx
    obtain ⟨hb',hu'⟩ := hx
    have hx' : 0 < ‖x‖ := by linarith
    let t := (r+c/2)/‖x‖
    have ht : 0 < t := by unfold t;positivity
    have ht' : t < 1 := (div_lt_one hx').mpr (by linarith)
    have he : t*‖x‖ = r+c/2 := div_mul_cancel₀ _ hx'.ne'
    have hl : ‖(t-1) • x‖ ≤ b-r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ht')]
      linarith
    apply Set.mem_iUnion.mpr
    refine ⟨⟨(t-1) • x,hl⟩,?_⟩
    change (f (x+(t-1) • x)).re < 0
    have hnorm : ‖x+(t-1) • x‖ = r+c/2 := by
      rw [show x + (t-1) • x = t • x by rw [sub_smul,one_smul];abel,
        norm_smul,Real.norm_eq_abs,abs_of_pos ht,he]
    exact h _ (by rw [hnorm];linarith) (by rw [hnorm];linarith)
  obtain ⟨s,hs⟩ := (compact_shell _ _ _).elim_finite_subcover U ho hu
  let W := fun (v : V) (x : Space d) => (f (x+v.val)).re
  let F := fun x => ∑ v ∈ s, W v x
  have hg : Good r f F := Good.sum s W fun v _ => shifted hr hf v.val
  have hn (x : Space d) (hx : b ≤ ‖x‖) (v : V) (_ : v ∈ s) : W v x ≤ 0 := by
    apply hf.tail
    have hn := norm_sub_norm_le x (-v.val)
    rw [norm_neg,sub_neg_eq_add] at hn
    linarith [v.property]
  have hz (x : Space d) (hx : x ∈ shell d b (b+c/2)) : F x < 0 :=
    sum_neg' (hn x hx.1) (by
      obtain ⟨v,hv,hw⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact ⟨v,hv,hw⟩)
  obtain ⟨K,hK,hm⟩ := normalize hg hz
  exact ⟨_,hg.scale hK.le,fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos hK.le (sum_nonpos (hn x hx)),hm⟩

#print axioms shell_neg
end Boundary
end Sharpness.Packing
