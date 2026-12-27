import FitMajor

/-! The normalized graph data used for large-scale estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}
variable {w : Space d → Space d} {a M : ℝ}
open Sharpness.Packing.Rigid.Localization

structure State (d : ℕ) (P : Params) where
  s : Finset (Space d)
  p : Space d
  R : ℝ
  large : 4*P.r ≤ R
  w : Space d → Space d
  good : Good P s p (6*R)
  harmonic : Harmonic P.r s w p (6*R)
  bound : ∀ x ∈ window s p (6*R), ‖w x‖ ≤ 1

variable (X : State d P)
namespace State
theorem pos : 0 < X.R := by linarith [P.hr,X.large]

theorem size :
    ((window X.s X.p (3*X.R)).card : ℝ) ≤ (8/P.r)^d * X.R^d := by
  have hr := P.hr
  have h := X.large
  have hp := X.pos
  have he := separated_count (d:=d) (s:=window X.s X.p (3*X.R)) hr
    (fun _ hx _ hy => X.good.sep (in_window.mp hx).1 (in_window.mp hy).1)
    (c:=X.p) (fun _ hx => (in_window.mp hx).2.le) (by positivity : 0 < 3*X.R)
  apply le_of_mul_le_mul_right _ (pow_pos (half_pos hr) d)
  refine he.trans ?_
  rw [← mul_pow,← mul_pow,show 8/P.r * X.R * (P.r/2) = 4*X.R by field_simp;norm_num]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem sub : window X.s X.p (3*X.R) ⊆ window X.s X.p (6*X.R) :=
  window_mono (by rw [dist_self];linarith [X.pos])

theorem mass_bound : mass (window X.s X.p (3*X.R)) X.w ≤ (8/P.r)^d * X.R^d := by
  have he : mass (window X.s X.p (3*X.R)) X.w ≤
      ∑ _x ∈ window X.s X.p (3*X.R), (1:ℝ) := by
    apply sum_le_sum
    intro x hx
    simpa using pow_le_pow_left₀ (norm_nonneg _) (X.bound _ (X.sub hx)) 2
  simpa using he.trans (by simpa using X.size : (∑ _x ∈ window X.s X.p (3*X.R), (1:ℝ)) ≤ _)

def raw (z : Space d) := Extension.ext P X.s X.p X.R X.w z

def vertex (y : Space d) := cut X.p X.R P.r y • X.w y

theorem total : X.R^2 * (∑ x ∈ X.s, row P.r X.s X.vertex x) ≤
    cost P d * ((8/P.r)^d * X.R^d) := by
  have he := X.large
  have hr := P.hr
  have hq : dist X.p X.p + 3*X.R ≤ 6*X.R := by rw [dist_self];linarith
  exact (full_energy (X.good.mono hq) (w:=X.w)
    (fun _ hx => X.harmonic _ (window_mono hq hx)) (by linarith)).trans
    (mul_le_mul_of_nonneg_left X.mass_bound (cost_pos _ _).le)

theorem raw_step (he : dist x y ≤ P.r) :
    ‖X.raw x - X.raw y‖^2 ≤
      4^P.N * Extension.envelope P X.s X.vertex x := by
  by_cases h : x ∈ ball X.p (5*X.R) ∧ y ∈ ball X.p (5*X.R)
  · exact Extension.env_near X.good X.large h.1 h.2 he
  have hh := X.large
  have hp := X.pos
  have hx : x ∉ ball X.p (4*X.R) := by
    intro hv
    apply h
    rw [mem_ball] at hv
    rw [mem_ball,mem_ball]
    constructor <;> linarith [dist_triangle y x X.p,dist_comm x y]
  have hy : y ∉ ball X.p (4*X.R) := by
    intro hv
    apply h
    rw [mem_ball] at hv
    rw [mem_ball,mem_ball]
    constructor <;> linarith [dist_triangle x y X.p]
  simp only [raw,Extension.ext,Set.indicator_of_notMem hx,Set.indicator_of_notMem hy,sub_self,
    norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  exact mul_nonneg (by positivity) (Extension.env_nonneg _ _ _ _)

#print axioms total
#print axioms raw_step
end State
end Sharpness.Packing.Rigid
