import Sharpness.SeriesRows
import Sharpness.HalfMass

/-! Normalized lattice exclusion with explicit analytic inputs. -/

set_option autoImplicit false
noncomputable section
open scoped FourierTransform SchwartzMap
namespace Sharpness
open Function HalfMass

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def radius (d : ℕ) : ℝ := Real.sqrt (2 * ((d/24+1 : ℕ) : ℝ))

theorem radius_sq (d : ℕ) : radius d ^ 2 = 2 * ((d/24+1 : ℕ) : ℝ) :=
  Real.sq_sqrt (by positivity)

theorem radius_pos (d : ℕ) : 0 < radius d := by unfold radius; positivity

structure PositiveFormula (r : ℝ) (A : ℕ → ℝ) (z : ℕ → V) : Prop where
  origin : z 0 = 0
  unit : A 0 = 1
  positive : ∀ i, 0 ≤ A i
  support : ∀ i : ℕ, i ≠ 0 → A i ≠ 0 → r ≤ ‖z i‖
  law : ∀ f : 𝓢(V, ℂ), IsRadial (f : V → ℂ) →
    HasSum (fun i => A i * ((f (z i)).re - (𝓕 f (z i)).re)) 0

theorem formula_bound {r : ℝ} {A : ℕ → ℝ} {z : ℕ → V}
    (h : PositiveFormula r A z) (hn : (Ratios V r).Nonempty) :
    1 ≤ sInf (Ratios V r) := by
  apply le_csInf hn
  rintro _ ⟨f,hf,rfl⟩
  have ht := sum_le_hasSum ({0} : Finset ℕ) (by
    intro i hi
    apply neg_nonneg.mpr
    by_cases ha : A i = 0
    · rw [ha, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (h.positive _) (sub_nonpos.mpr
      ((hf.tail _ (h.support i (by simpa using hi) ha)).trans (hf.nonneg _))))
    (h.law f hf.radial).neg
  rw [Finset.sum_singleton, h.origin, h.unit, one_mul, neg_zero, neg_nonpos] at ht
  exact (one_le_div hf.pos).mpr (sub_nonneg.mp ht)

theorem ratios_bdd (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (r : ℝ) :
    BddBelow (Ratios V r) := by
  refine ⟨0,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (div_pos hf.first_pos hf.pos).le

theorem cutoff_mono {r s : ℝ} (hrs : r ≤ s) (hn : (Ratios V r).Nonempty) :
    (Ratios V s).Nonempty ∧ sInf (Ratios V s) ≤ sInf (Ratios V r) := by
  have sub : Ratios V r ⊆ Ratios V s := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,{ hf with tail := fun x hx => hf.tail x (hrs.trans hx) },rfl⟩
  exact ⟨hn.mono sub, csInf_le_csInf (ratios_bdd V s) hn sub⟩

/-- The hypotheses in this finite-range reduction are a positive summation formula
and, if the infimum is one at the extremal radius, the two profiles
with the untruncated modular and dilation identities. -/
def ModularInput (d : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Prop :=
  ∃ (A : ℕ → ℝ) (z : ℕ → V), PositiveFormula (radius d) A z ∧
    (sInf (Ratios V (radius d)) = 1 →
      ∃ b F H, JetRank.Endpoint d b A F H)

theorem lower_or_strict {d : ℕ} (hd : Module.finrank ℝ V = d)
    (hpos : 0 < d) (hm : 8 ∣ d) (hn : (Ratios V (radius d)).Nonempty)
    (small : d < 1000 → ModularInput d V)
    (large : 1000 ≤ d → ∃ R : ℝ, 0 < R ∧ R^2 = 9*(d:ℝ)/100 ∧ Strict V R) :
    1 ≤ sInf (Ratios V (radius d)) ∧
      (sInf (Ratios V (radius d)) = 1 → d = 8 ∨ d = 24) := by
  by_cases hd' : d < 1000
  · obtain ⟨A,z,law,eq⟩ := small hd'
    refine ⟨formula_bound law hn, ?_⟩
    intro he
    obtain ⟨b,F,H,endpoint⟩ := eq he
    exact (JetRank.compatible_iff d hpos hm).mp endpoint.compatible
  · obtain ⟨R,hR,hR2,hM⟩ := large (by omega)
    have h := exclusion d hd (by omega) (radius_pos d) hR (radius_sq d).le hR2 hM hn
    exact ⟨h.le, fun he => (h.ne he.symm).elim⟩

theorem normalized_lattice {ι : Type*} [Nonempty ι] (X : ι → V)
    (heven : ∀ i, ∃ m : ℕ, ‖X i‖ ^ 2 = 2 * m)
    (hP : ThetaPhase.GaussianPoisson X) {d : ℕ}
    (hd : Module.finrank ℝ V = d) (hpos : 0 < d) {r : ℝ}
    (hmin : r^2 ≤ 2 * ((d/24+1 : ℕ) : ℝ)) (heq : sInf (Ratios V r) = 1)
    (small : d < 1000 → ModularInput d V)
    (large : 1000 ≤ d → ∃ R : ℝ, 0 < R ∧ R^2 = 9*(d:ℝ)/100 ∧ Strict V R) :
    d=8 ∨ d=24 := by
  have hm : 8 ∣ d := hd ▸ ThetaPhase.eight_dvd_of_poisson X heven hP
  have hn : (Ratios V r).Nonempty := by
    by_contra! h
    simp [h] at heq
  have hr : r ≤ radius d := by
    nlinarith [radius_pos d, radius_sq d]
  obtain ⟨hn',hle⟩ := cutoff_mono hr hn
  obtain ⟨hlo,hres⟩ := lower_or_strict hd hpos hm hn' small large
  exact hres (le_antisymm (hle.trans_eq heq) hlo)

#print axioms radius_sq
#print axioms radius_pos
#print axioms formula_bound
#print axioms ratios_bdd
#print axioms cutoff_mono
#print axioms lower_or_strict
#print axioms normalized_lattice

end Sharpness
