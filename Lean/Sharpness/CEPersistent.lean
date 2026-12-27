import Sharpness.CEFinal

/-! Neighborhoods that can be uniformly excluded by arbitrarily close
Fourier competitors. The competitors need not converge or attain the infimum. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Metric FourierTransform
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {f g : 𝓢(Space d, ℂ)}

theorem feasible_scale {a : ℝ} (ha : 0 < a) (hf : Feasible f r) : Feasible (a • f) r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y h
    simp only [smul_apply,hf.radial h]
  · intro x
    simp [hf.real]
  · intro x
    simp [fourier_smul,hf.realHat]
  · simpa [fourier_smul] using mul_pos ha hf.pos
  · intro x
    simpa [fourier_smul] using mul_nonneg ha.le (hf.nonneg x)
  · intro x hx
    simpa using mul_nonpos_of_nonneg_of_nonpos ha.le (hf.tail x hx)

theorem feasible_add (hf : Feasible f r) (hg : Feasible g r) : Feasible (f+g) r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y h
    simp only [add_apply,hf.radial h,hg.radial h]
  · intro x
    simp [hf.real,hg.real]
  · intro x
    simp [hf.realHat,hg.realHat]
  · simpa  using add_pos hf.pos hg.pos
  · intro x
    simpa  using add_nonneg (hf.nonneg x) (hg.nonneg x)
  · intro x hx
    simpa using add_nonpos (hf.tail x hx) (hg.tail x hx)

theorem normalize_test (hf : Feasible f r) :
    ∃ g : 𝓢(Space d, ℂ), Feasible g r ∧ (𝓕 g 0).re = 1 ∧
      ∀ x, (g x).re = (𝓕 f 0).re⁻¹ * (f x).re := by
  refine ⟨_,feasible_scale (inv_pos.mpr hf.pos) hf,?_,fun x => by simp⟩
  simp [fourier_smul,hf.pos.ne']

def Excludable (r : ℝ) (U : Set (Space d)) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε →
    ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ (𝓕 f 0).re = 1 ∧ (f 0).re < 1+ε ∧
      ∀ x ∈ U, r ≤ ‖x‖ → (f x).re ≤ -b

def Persistent (r : ℝ) (x : Space d) : Prop :=
  ∀ U : Set (Space d), IsOpen U → x ∈ U → ¬ Excludable r U

theorem excludable_empty (hr : 0 < r) (hl : LP d r = 1) :
    Excludable r (∅ : Set (Space d)) := by
  refine ⟨1,one_pos,?_⟩
  intro ε hε
  obtain ⟨f,hf,hc⟩ := near_test d hr hε
  obtain ⟨g,hg,hu,hv⟩ := normalize_test hf
  rw [hl,mul_one,cost,div_eq_inv_mul] at hc
  exact ⟨g,hg,hu,(hv 0).trans_lt hc,by simp⟩

theorem Excludable.union {U W : Set (Space d)} (hu : Excludable r U) (hw : Excludable r W) :
    Excludable r (U ∪ W) := by
  obtain ⟨a,ha,h₁⟩ := hu
  obtain ⟨b,hb,h₂⟩ := hw
  refine ⟨min a b / 2,by positivity,?_⟩
  intro ε hε
  obtain ⟨f,hf,hf₁,hf₂,hf₃⟩ := h₁ ε hε
  obtain ⟨g,hg,hg₁,hg₂,hg₃⟩ := h₂ ε hε
  refine ⟨_,feasible_scale (by norm_num : (0:ℝ)<1/2) (feasible_add hf hg),?_,?_,?_⟩
  · norm_num [fourier_smul,hf₁,hg₁]
  · simp only [smul_apply,add_apply,Complex.smul_re,smul_eq_mul,Complex.add_re]
    linarith
  intro x hx hrx
  simp only [smul_apply,add_apply,Complex.smul_re,smul_eq_mul,Complex.add_re]
  rcases hx with hx|hx
  · linarith [min_le_left a b,hf₃ x hx hrx,hg.tail x hrx]
  · linarith [min_le_right a b,hg₃ x hx hrx,hf.tail x hrx]

theorem excludable_biUnion {ι : Type*} (hr : 0 < r) (hl : LP d r = 1)
    (U : ι → Set (Space d)) (hu : ∀ i, Excludable r (U i)) (t : Finset ι) :
    Excludable r (⋃ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using excludable_empty hr hl
  | @insert a t _ ih => simpa using (hu a).union ih

theorem persistent_zero {x : Space d} (hx : r ≤ ‖x‖) (hp : Persistent r x)
    (hf : Feasible f r) (hc : cost f = 1) : f x = 0 := by
  obtain ⟨g,hg,hu,hv⟩ := normalize_test hf
  have hz : (g x).re = 0 := by
    by_contra hn
    have hh := lt_of_le_of_ne (hg.tail x hx) hn
    let b := -(g x).re / 2
    let U := {y | (g y).re < -b}
    have hop : IsOpen U := isOpen_lt g.continuous.re continuous_const
    apply hp U hop (show (g x).re < -b by unfold b;linarith)
    refine ⟨b,by unfold b;linarith,?_⟩
    intro ε hε
    refine ⟨g,hg,hu,?_,fun _ h _ => le_of_lt h⟩
    rw [cost,div_eq_inv_mul] at hc
    rw [hv,hc]
    linarith
  rw [hv,mul_eq_zero] at hz
  exact Complex.ext (hz.resolve_left (inv_pos.mpr hf.pos).ne') (hf.real x)

#print axioms excludable_biUnion
#print axioms persistent_zero
end Sharpness.Packing
