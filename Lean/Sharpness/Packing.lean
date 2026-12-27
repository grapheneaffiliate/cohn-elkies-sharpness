import Sharpness.LatticeCase
import Sharpness.Feasibility
import Sharpness.LowRanks

/-!
# A conditional reduction for the two density extrema

This file records a sufficient set of hypotheses for a reduction.
The final proof uses the geometric and analytic dichotomy in
ExpExclude and the two constructions in Proposed. The combined
result is in EightAndTwentyFour.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open Filter MeasureTheory HalfMass
open scoped FourierTransform SchwartzMap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Separated {d : ℕ} (r : ℝ) (S : Set (Space d)) : Prop :=
  S.Pairwise fun x y => r ≤ dist x y

/-- Upper number density. Use the extended nonnegative reals throughout
so that an unbounded sequence cannot silently have upper limit zero. -/
def upper {d : ℕ} (S : Set (Space d)) : ENNReal :=
  limsup (fun R : ℝ =>
    (↑(S ∩ Metric.ball 0 R).encard : ENNReal) / volume (Metric.ball (0 : Space d) R)) atTop

def density (d : ℕ) (r : ℝ) : ENNReal :=
  ⨆ S : Set (Space d), ⨆ _ : Separated r S, upper S

def LP (d : ℕ) (r : ℝ) : ℝ := sInf (Ratios (Space d) r)

def Comparison (d : ℕ) (r : ℝ) : Prop :=
  ∀ (S : Set (Space d)), Separated r S → ∀ t ∈ Ratios (Space d) r,
    upper S ≤ ENNReal.ofReal t

def Matched (d : ℕ) (r : ℝ) : Prop :=
  ∃ S : Set (Space d), Separated r S ∧
    ∃ t ∈ Ratios (Space d) r, ENNReal.ofReal t ≤ upper S

theorem upper_bound {d : ℕ} {r : ℝ} (h : Comparison d r)
    (hn : (Ratios (Space d) r).Nonempty) :
    density d r ≤ ENNReal.ofReal (LP d r) := by
  refine iSup_le fun S => iSup_le fun hS => ?_
  have hfin : upper S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h S hS _ hn.choose_spec)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  apply le_csInf hn
  intro t ht
  have hnneg : 0 ≤ t := by
    obtain ⟨f,hf,rfl⟩ := ht
    exact (div_pos hf.first_pos hf.pos).le
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h S hS t ht)
  rwa [ENNReal.toReal_ofReal hnneg] at he

theorem sharp_of_matched {d : ℕ} {r : ℝ} (h : Comparison d r)
    (hpair : Matched d r) : density d r = ENNReal.ofReal (LP d r) := by
  obtain ⟨S,hS,t,ht,hl⟩ := hpair
  refine le_antisymm (upper_bound h ⟨t,ht⟩) ?_
  exact (ENNReal.ofReal_le_ofReal (csInf_le (ratios_bdd (Space d) r) ht)).trans
    (hl.trans (le_iSup_of_le S (le_iSup_of_le hS le_rfl)))

/-- Explicit geometric target after changing the length scale to make
the fundamental volume one. X is indexed by its points. -/
def Model (d : ℕ) : Prop :=
  ∃ (X : Set (Space d)) (_ : Nonempty X) (a : ℝ),
    0 < a ∧ (∀ x : X, ∃ m : ℕ, ‖(x : Space d)‖^2 = 2*m) ∧
      ThetaPhase.GaussianPoisson ((↑) : X → Space d) ∧
      a^2 ≤ 2 * ((d/24+1 : ℕ) : ℝ) ∧ LP d a = 1

/-- Published upper and lower comparisons in the normalization with
separation two. The powers make the same inputs meaningful for any r. -/
def LowInputs (d : ℕ) (r : ℝ) : Prop :=
  (d = 3 → 18398089 / 10^8 < (r/2)^3 * LP d r ∧
    LowRanks.ballVolume 3 * ((r/2)^3 * (density d r).toReal) ≤ 770271 / 10^6) ∧
  (d = 4 → 12914461 / 10^8 < (r/2)^4 * LP d r ∧
    LowRanks.ballVolume 4 * ((r/2)^4 * (density d r).toReal) ≤ 636108 / 10^6)

def LargeInput (d : ℕ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ R^2 = 9*(d:ℝ)/100 ∧ Strict (Space d) R

/-- Conditional implication for the actual density and ratio infimum.
Each unresolved mathematical input is an explicit argument. -/
theorem classification_from_inputs (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (compare : Comparison d r)
    (low : LowInputs d r)
    (geometric : 5 ≤ d → density d r = ENNReal.ofReal (LP d r) → Model d)
    (modular : 8 ∣ d → d < 1000 → ModularInput d (Space d))
    (mellin : 8 ∣ d → 1000 ≤ d → LargeInput d)
    (examples : d = 8 ∨ d = 24 → Matched d r) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  refine ⟨upper_bound compare (Ratios_nonempty _ hr),?_,fun h => sharp_of_matched compare (examples h)⟩
  intro h
  have feasible := Ratios_nonempty (Space d) hr
  have hn : 0 ≤ LP d r := by
    apply le_csInf feasible
    rintro _ ⟨f,hf,rfl⟩
    exact (div_pos hf.first_pos hf.pos).le
  have he : (density d r).toReal = LP d r := by rw [h, ENNReal.toReal_ofReal hn]
  rcases (show d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with h3 | h4 | h5
  · obtain ⟨lb,ub⟩ := low.1 h3
    have hx := LowRanks.three _ _ lb ub
    rw [he] at hx
    exact (lt_irrefl _ hx).elim
  · obtain ⟨lb,ub⟩ := low.2 h4
    have hx := LowRanks.four _ _ lb ub
    rw [he] at hx
    exact (lt_irrefl _ hx).elim
  · obtain ⟨X,hX,a,_,even,poisson,hm,hB⟩ := geometric h5 h
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    have h8 := ThetaPhase.eight_dvd_of_poisson ((↑) : X → Space d) even poisson
    rw [hdim] at h8
    exact normalized_lattice _ even poisson hdim (by omega) hm hB (modular h8) (mellin h8)

#print axioms upper_bound
#print axioms sharp_of_matched
#print axioms classification_from_inputs

end Sharpness.Packing
