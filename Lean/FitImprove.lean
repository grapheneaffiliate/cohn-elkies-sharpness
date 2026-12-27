import FitCayley

/-! Uniform improvement on a fixed fraction of a growing ball by an exact isometry. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

def Improved (Y : State d P) (t ε : ℝ) :=
  ∃ (O : Orth d) (b : Space d), ∀ x ∈ coreSet Y,
    ‖(x-Y.p)+(2*t) • Y.w x - (O (x-Y.p)+(2*t) • b)‖ ≤ 2*t*ε

theorem improve_aux {K : Op d} (he : Exact Y t) (hε : 0 < ε)
    (hk : Skew K) (hl : 2*‖K‖^2/ε ≤ Y.R)
    (h : ∀ x ∈ coreSet Y, ‖Y.w x - (v + K (location Y x))‖ < ε/2) : Improved Y t ε := by
  obtain ⟨O,hO⟩ := cayley hk (t/Y.R)
  have hr := Y.pos
  have ht := he.nonneg
  refine ⟨O,v,fun x hx => ?_⟩
  have hn : ‖x-Y.p‖ ≤ Y.R := by
    rw [← dist_eq_norm]
    linarith [(in_window.mp hx).2]
  have hc : 2*(t/Y.R)^2 * ‖K‖^2 * ‖x-Y.p‖ ≤ t*ε := by
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*(t/Y.R)^2 * ‖K‖^2)).trans ?_
    rw [show 2*(t/Y.R)^2 * ‖K‖^2 * Y.R = t*(t*(2*‖K‖^2/Y.R)) by field_simp]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) he.cap).trans
      ((div_le_iff₀ hr).mpr (by linarith [(div_le_iff₀ hε).mp hl]))) ht
  have heq : (x-Y.p)+(2*t) • Y.w x - (O (x-Y.p)+(2*t) • v) =
      (x-Y.p+ (2*(t/Y.R)) • K (x-Y.p) - O (x-Y.p)) +
      (2*t) • (Y.w x - (v + K (location Y x))) := by
    rw [location,scale,map_smul,div_eq_mul_inv]
    module
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add ((hO _).trans hc) ?_).trans_eq
    (show t*ε+2*t*(ε/2)=2*t*ε by ring))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
  exact mul_le_mul_of_nonneg_left (h x hx).le (by positivity)

theorem improvement (P : Params) (d : ℕ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ Y : State d P, ∀ t, Exact Y t → L ≤ Y.R → Improved Y t ε := by
  by_contra! hn
  choose X α hx using fun n : ℕ => hn (n+1) (by positivity)
  have hr : Tendsto (fun n => (X n).R) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (fun n => (le_add_of_nonneg_right zero_le_one).trans (hx n).2.1)
      tendsto_natCast_atTop_atTop
  obtain ⟨b,K,hk,h⟩ := common_motion (X:=X) (α:=α) hr (fun n => (hx n).1)
  obtain ⟨n,ha,hb⟩ := ((h _ (half_pos hε)).and
    ((hr.mono_left fine).eventually (eventually_ge_atTop (2*‖K‖^2/ε)))).exists
  exact (hx n).2.2 (improve_aux (hx n).1 hε hk hb ha)

#print axioms improvement
end RigidPair
end Sharpness.Packing.Rigid
