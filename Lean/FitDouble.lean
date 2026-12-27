import FitShift

/-! First enlarge a patch along a fixed ultrafilter, then shrink the comparison scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent

def U : Ultrafilter ℕ := Ultrafilter.of atTop

theorem fine : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem lim_bdd {f : ℕ → ℝ} {b : ℝ} (hf : ∀ᶠ n in (U : Filter ℕ), |f n| ≤ b) :
    Tendsto f (U : Filter ℕ) (𝓝 ((U : Filter ℕ).limUnder f)) := by
  have hm : Set.Icc (-b) b ∈ U.map f := by
    change ∀ᶠ n in (U : Filter ℕ), f n ∈ Set.Icc (-b) b
    exact hf.mono (fun _ hn => abs_le.mp hn)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have hl : Tendsto f (U : Filter ℕ) (𝓝 a) := ha
  rwa [hl.limUnder_eq]

abbrev Ix := ℕ × ℕ

def both : Filter Ix := (atTop : Filter ℕ).bind (fun k => (U : Filter ℕ).map (Prod.mk k))

theorem double {p : Ix → Prop} : (∀ᶠ i in both, p i) ↔
    ∀ᶠ k in atTop, ∀ᶠ n in (U : Filter ℕ), p (k,n) := by
  simp only [both,eventually_bind,eventually_map]

instance both_ne : both.NeBot := by
  rw [neBot_iff]
  intro h
  have hf : ∀ᶠ _ in both, False := by simp [h]
  obtain ⟨k,hk⟩ := (double.mp hf).exists
  exact hk.exists.choose_spec

theorem fst_top : Tendsto Prod.fst both atTop := by
  exact tendsto_atTop.mpr (fun a => double.mpr
    ((eventually_ge_atTop a).mono (fun _ h => .of_forall fun _ => h)))

theorem snd_U : Tendsto Prod.snd both (U : Filter ℕ) := by
  refine tendsto_def.mpr (fun A hA => ?_)
  exact double.mpr (.of_forall fun _ => hA)

theorem snd_top : Tendsto Prod.snd both atTop := snd_U.mono_right fine

theorem twice {f : Ix → ℝ} {g : ℕ → ℝ} {a : ℝ}
    (h : ∀ k, Tendsto (fun n => f (k,n)) (U : Filter ℕ) (𝓝 (g k)))
    (h' : Tendsto g atTop (𝓝 a)) :
    Tendsto f both (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => double.mpr ?_)
  filter_upwards [Metric.tendsto_nhds.mp h' _ (half_pos hε)] with k hk
  filter_upwards [Metric.tendsto_nhds.mp (h k) _ (half_pos hε)] with n hn
  exact (dist_triangle (f (k,n)) (g k) a).trans_lt (by linarith)

def N (i : Ix) : ℝ := 2^i.1
def h (i : Ix) : ℝ := (N i)⁻¹
theorem Npos (i : Ix) : 0 < N i := by unfold N; positivity
theorem hpos (i : Ix) : 0 < h i := inv_pos.mpr (Npos i)
theorem Nh (i : Ix) : N i * h i = 1 := mul_inv_cancel₀ (Npos _).ne'
theorem Ntop : Tendsto N both atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp fst_top
theorem hzero : Tendsto h both (𝓝 0) := Ntop.inv_tendsto_atTop

variable {X : ℕ → State d P}

theorem mesh (hr : Tendsto (fun n => (X n).R) atTop atTop) :
    Tendsto (fun i => N i * (X i.2).R⁻¹) both (𝓝 0) := by
  refine twice (g:=fun _ => 0) (fun k => ?_) tendsto_const_nhds
  simpa [N] using (hr.inv_tendsto_atTop.mono_left fine).const_mul ((2:ℝ)^k)

#print axioms twice
#print axioms mesh
end Tangent
end Sharpness.Packing.Rigid
