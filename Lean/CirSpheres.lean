import CirExtract

/-! A single cutoff for all translated integral forms with the specified local conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

def countWeight (d : ℕ) (r : ℝ) := Real.sqrt r ^ (d-2)

theorem countWeight_nn (d : ℕ) (r : ℝ) : 0 ≤ countWeight d r := by
  unfold countWeight;positivity

theorem countWeight_pos (d : ℕ) (hr : 0 < r) : 0 < countWeight d r := by
  unfold countWeight;positivity

theorem countWeight_div (d : ℕ) (hr : 0 ≤ r) (a : ℝ) :
    countWeight d (r/a) = countWeight d r / countWeight d a := by
  rw [countWeight,Real.sqrt_div hr,div_pow];rfl

theorem spheres (hd : 5 ≤ d) :
    ∃ m : ℕ, ∀ {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
      {a : ℝ} {x : Space d} {n K : ℕ}, Sieve L a x n K → Clears n m →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop, (∃ i : ℤ, r-Q a x = i) →
        ∃ s : Finset (Space d), (∀ y ∈ s, y ∈ L ∧ Q a (x+y) = r) ∧
          c * countWeight d r ≤ s.card := by
  obtain ⟨t,e,m,ht,he,h⟩ := dominance hd
  refine ⟨m,?_⟩
  intro L hL hL' a x n K hs hm
  obtain ⟨B,rfl⟩ := lattice_frame L
  let c := e * factor d a / (ZLattice.covolume (lattice B) volume * Real.exp (-t))
  have hc : 0 < c := div_pos (mul_pos he (factor_pos d hs.form.pos))
    (mul_pos (ZLattice.covolume_pos _ volume) (Real.exp_pos _))
  refine ⟨c/countWeight d t,div_pos hc (countWeight_pos d ht),?_⟩
  have hl : Tendsto (fun r : ℝ => Real.sqrt (r/t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const ht)
  filter_upwards [eventually_gt_atTop 0,hl.eventually (h hs hm)] with r hr hp
  intro hi
  have hR := Real.sqrt_pos.mpr (div_pos hr ht)
  have hRt : (Real.sqrt (r/t))^2*t = r := by
    rw [Real.sq_sqrt (div_pos hr ht).le,div_mul_cancel₀ _ ht.ne']
  obtain ⟨s,h₁,h₂⟩ := extract_shell hd hs hR (t:=t) (by rwa [hRt]) hp
  rw [hRt] at h₁
  refine ⟨s,h₁,?_⟩
  change c * countWeight d (r/t) ≤ _ at h₂
  rw [countWeight_div d hr.le,← mul_div_assoc] at h₂
  rwa [div_mul_eq_mul_div]

#print axioms countWeight_div
#print axioms spheres
end Sharpness.Packing.Periodic.Circle
