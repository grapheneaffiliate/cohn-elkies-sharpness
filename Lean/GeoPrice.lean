import GeoShell

/-! A single continuous interaction that penalizes every bounded noncontact. -/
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

def Reaches (r c b : ℝ) (f : Space d → ℂ) : Prop :=
  ∃ F : Space d → ℝ, Good r f F ∧ (∀ x, r+c ≤ ‖x‖ → F x ≤ 0) ∧
      ∀ x ∈ shell d (r+c) b, F x ≤ -1

theorem reach_step (hr : 0 < r) (hf : IntegrableOptimizer r f) {c b : ℝ} (hc : 0 < c)
    (h : ∀ x : Space d, r < ‖x‖ → ‖x‖ < r+c → (f x).re < 0)
    (hb : r+c ≤ b) (ha : Reaches r c b f) : Reaches r c (b+c/2) f := by
  obtain ⟨F,hF,hn,hm⟩ := ha
  obtain ⟨G,hG,h₁,h₂⟩ := shell_neg hr hf hc h hb
  obtain ⟨C,hC,hb'⟩ := bound_on hG b (by linarith)
  have hK : 0 < C+1 := by positivity
  have hp (x) (hx : r+c ≤ ‖x‖) (hy : ‖x‖ ≤ b) : (C+1)*F x + G x ≤ -1 := by
    linarith only [mul_le_mul_of_nonneg_left (hm x ⟨hx,hy⟩) hK.le,hb' x hy]
  refine ⟨_,(hF.scale hK.le).add hG,?_,?_⟩
  · intro x hx
    rcases le_total ‖x‖ b with hy|hy
    · exact (hp x hx hy).trans (by norm_num)
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hK.le (hn x hx)) (h₁ x hy)
  · rintro x ⟨hx,hu⟩
    rcases le_total ‖x‖ b with hy|hy
    · exact hp x hx hy
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hK.le (hn x hx))).trans
      (h₂ x ⟨hy,hu⟩)

theorem reach_all (hr : 0 < r) (hf : IntegrableOptimizer r f) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : Space d, r < ‖x‖ → ‖x‖ < r+c → (f x).re < 0) (B : ℝ) :
    Reaches r c B f := by
  have hh (n : ℕ) : Reaches r c (r+c+((n:ℝ)+1)*(c/2)) f := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero,zero_add,one_mul] using
        (show Reaches r c (r+c+c/2) f from shell_neg hr hf hc h le_rfl)
    | succ n ih =>
      rw [Nat.cast_succ,add_mul _ 1,one_mul,← add_assoc]
      exact reach_step hr hf hc h (le_add_of_nonneg_right (by positivity)) ih
  obtain ⟨n,hn⟩ := exists_nat_gt (B/(c/2))
  have he : B ≤ r+c+((n:ℝ)+1)*(c/2) := by
    linarith only [(div_lt_iff₀ (half_pos hc)).mp hn,hr,hc]
  obtain ⟨F,hF,h₁,h₂⟩ := hh n
  exact ⟨F,hF,h₁,fun x hx => h₂ x ⟨hx.1,hx.2.trans he⟩⟩

theorem interaction (hr : 0 < r) (hf : IntegrableOptimizer r f) (hs : SimpleContact r f)
    (hδ : 0 < δ) (B : ℝ) :
    ∃ (H : Space d → ℝ) (C : ℝ), Good r f H ∧ 0 < C ∧
      (∀ x, ‖x‖ = r → H x ≤ C) ∧ (∀ x, r+δ ≤ ‖x‖ → H x ≤ 0) ∧
      ∀ x, r+δ ≤ ‖x‖ → ‖x‖ ≤ B → H x ≤ -1 := by
  obtain ⟨c,hc,h⟩ := hs.gap
  obtain ⟨F,hF,hn,hm⟩ := reach_all hr hf (lt_min hδ hc) (fun x hx hy =>
    h x hx (hy.trans_le (by gcongr;exact min_le_right _ _))) B
  obtain ⟨C,hC,hb⟩ := bound_on hF r hr
  have hle : r + min δ c ≤ r + δ := by gcongr;exact min_le_left _ _
  exact ⟨F,C,hF,hC,fun x hx => hb x hx.le,fun x hx => hn x (hle.trans hx),
    fun x hx hy => hm x ⟨hle.trans hx,hy⟩⟩

#print axioms reach_all
#print axioms interaction
end Boundary
end Sharpness.Packing
