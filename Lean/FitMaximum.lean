import FitSlope

/-! A discrete maximum estimate obtained by covering the possible slopes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Support
variable {u : Space d → ℝ} {a M A : ℝ} {v w : Space d}

def diameter (P : Params) (d : ℕ) (A : ℝ) :=
  (3:ℝ)^d * (A * P.r^2) / (P.δ/2)

theorem pos (P : Params) (d : ℕ) (hA : 0 < A) : 0 < diameter P d A := by
  have hr := P.hr
  have hδ := P.hδ
  unfold diameter
  positivity

theorem small (g : Good P s p R) (h : Harmonic P.r s u p R)
    (hR : 2*P.r ≤ R) (hx : x ∈ window s p (R/2)) (hA : 0 < A)
    (hv : Supports s p R A u x v) (hw : Supports s p R A u x w) :
    dist v w < diameter P d A := by
  rw [dist_eq_norm]
  rcases (norm_nonneg (v-w)).eq_or_lt with he|he
  · exact he.symm.trans_lt (pos P d hA)
  have hr := P.hr
  have hx' := window_mono (s:=s) (show dist p p + R/2 ≤ R by rw [dist_self];linarith) hx
  have hh : ‖‖v-w‖⁻¹ • (v-w)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ he.ne']
  obtain ⟨y,hy,hxy,hlt⟩ := g.inward _ hx' _ hh
  rw [real_inner_smul_left,inv_mul_eq_div,lt_div_iff₀ he] at hlt
  unfold diameter
  rw [lt_div_iff₀ (half_pos P.hδ),mul_comm]
  exact hlt.trans_le (score_bound g h hR hx hA hv hw (mem_contacts.mpr ⟨hy,hxy⟩))

theorem many (g : Good P s p R) (h : Harmonic P.r s u p R) (hR : 2*P.r ≤ R)
    (hp : p ∈ s) (ha : 0 < a) (hm : a ≤ u p) (hu : ∀ x ∈ window s p R, u x ≤ M) :
    (a/2 * R)^d ≤ (((window s p (R/2)).filter (fun x => a/2 ≤ u x)).card : ℝ)
      * (diameter P d (8*M))^d := by
  classical
  have hR' : 0 < R := by linarith [P.hr]
  have h0 : p ∈ window s p R := by simp [in_window,hp,hR']
  have hM : 0 < M := ha.trans_le (hm.trans (hu _ h0))
  let b (x : Space d) := Classical.epsilon (Supports s p R (8*M) u x)
  refine covering_count (pos P d (by positivity)) (by positivity) b (c:=0) ?_
  intro v hv
  rw [mem_ball,dist_zero_right] at hv
  obtain ⟨x,hx,hu',hvx⟩ := peak hp hR' ha hm hu hv
  have hb : Supports s p R (8*M) u x (b x) :=
    Classical.epsilon_spec (show ∃ w, Supports s p R (8*M) u x w from ⟨v,hvx⟩)
  exact ⟨x,mem_filter.mpr ⟨hx,hu'⟩,small g h hR hx (by positivity) hvx hb⟩

#print axioms many
end Support
end Sharpness.Packing.Rigid
