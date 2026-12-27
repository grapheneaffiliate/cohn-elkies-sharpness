import Sharpness.CEPatch
import Sharpness.CECell
import Sharpness.CEFiniteCount
import Sharpness.CEFiniteSpan

/-! A dense finite configuration forces an even lattice of covolume one. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory Filter Metric
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {R r : ℝ}

def EvenCertificate (d : ℕ) (r : ℝ) : Prop :=
  ∃ (L : Submodule ℤ (Space d)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    IntegralHull L ∧ ZLattice.covolume L volume = 1 ∧
    (∀ x ∈ L, ∃ m : ℕ, ‖x‖^2 = 2*m) ∧ Separated r (L : Set (Space d))

theorem finite_lattice (hr : 0 < r) (s : Finset (Space d)) (hs : Separated r (s : Set (Space d)))
    (hg : SquaredGrid 2 (s : Set (Space d))) (hb : ∀ x ∈ s, x ∈ ball (0 : Space d) R)
    (hc : 1 / Real.sqrt 2 * vol d (R+r+2*(d:ℝ)*r) < (s.card:ℝ))
    (b : Module.Basis (Fin d) ℝ (Space d))
    (hbasis : ∀ i, b i ∈ hullZ (s : Set (Space d)) ∧ ‖b i‖ ≤ 2*r) :
    EvenCertificate d r := by
  let L := hullZ (s : Set (Space d))
  let _ : DiscreteTopology L := hullZ_discrete hg
  have ht : Submodule.span ℝ (L : Set (Space d)) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact (hbasis i).1
  let _ : IsZLattice ℝ L := ⟨ht⟩
  have hi : IntegralHull L := fun _ hx _ hy => hullZ_integral hg hx hy
  obtain ⟨F,hF,hsub⟩ := small_fundamental_domain L b (fun i => (hbasis i).1)
    (fun i => (hbasis i).2)
  have hv : 0 ≤ vol d (R+r+2*(d:ℝ)*r) := ENNReal.toReal_nonneg
  have hn : (0:ℝ) < s.card := lt_of_le_of_lt (by positivity) hc
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < s.card by exact_mod_cast hn)
  have hz' : ∀ x ∈ s, x-z ∈ L := fun x hx => sub_mem_hullZ (S := (s : Set (Space d))) hx hz
  have hcnt := lattice_finite_bound L F hF hsub z s hz' hb
  have hu : vol d (R+2*(d:ℝ)*r) ≤ vol d (R+r+2*(d:ℝ)*r) :=
    vol_mono _ (by linarith)
  have hlt : ZLattice.covolume L volume < Real.sqrt 2 := by
    rw [one_div,inv_mul_lt_iff₀ (by positivity : 0 < Real.sqrt 2)] at hc
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [mul_comm (s.card:ℝ) (Real.sqrt 2)]
    exact (hcnt.trans hu).trans_lt hc
  have he := covolume_eq_one_of_lt_sqrt_two L hi hlt
  refine ⟨L,inferInstance,inferInstance,hi,he,fun _ hx => hullZ_even hg hx,?_⟩
  intro x hx y hy hn
  by_contra! h
  have hxy : ‖x-y‖ ≤ r := by rw [← dist_eq_norm]; exact h.le
  obtain ⟨u,hu,v,hv',huv⟩ := dense_window_differences L F hF hsub z s hz' hb
    hr he.ge hc (L.sub_mem hx hy) hxy
  have hne : u ≠ v := sub_ne_zero.mp (huv ▸ sub_ne_zero.mpr hn)
  apply h.not_ge
  rw [dist_eq_norm,huv,← dist_eq_norm]
  exact hs hu hv' hne

#print axioms finite_lattice

end Sharpness.Packing
