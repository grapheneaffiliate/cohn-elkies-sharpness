import Sharpness.ExPoisson

/-!
# Positive summation formulas and simultaneous lattice zeros

A nonzero difference controls the error of both transforms by the
single ratio deficit, with no restriction on the difference length.
-/
set_option autoImplicit false
open MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass

variable {d : ℕ} {r : ℝ} (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem lattice_enumeration (hd : 0 < d) : ∃ e : ℕ ≃ L, e 0 = 0 := by
  classical
  have hp : 0 < Module.finrank ℤ L := by
    rw [ZLattice.rank ℝ L]
    simpa [Space] using hd
  have : Infinite L := Module.infinite_of_finrank_pos hp
  let _ := Encodable.ofCountable L
  let _ := Denumerable.ofEncodableOfInfinite L
  let e := (Denumerable.eqv L).symm
  exact ⟨e.trans (Equiv.swap (e 0) 0),Equiv.swap_apply_left _ _⟩

theorem lattice_positive_formula (hd : 0 < d) (hi : IntegralHull L)
    (hv : ZLattice.covolume L volume = 1) (hs : Separated r (L : Set (Space d))) :
    ∃ e : ℕ ≃ L, e 0 = 0 ∧ PositiveFormula r (fun _ => 1)
      (fun n => (e n : Space d)) := by
  obtain ⟨e,he⟩ := lattice_enumeration L hd
  refine ⟨e,he,by simp [he],rfl,fun _ => zero_le_one,?_,?_⟩
  · intro i hi _
    have hn : (e i : Space d) ≠ 0 := by
      intro heq
      exact hi (e.injective (by rw [he]; exact Subtype.ext heq))
    simpa using hs (e i).property L.zero_mem hn
  · intro f _
    simpa only [Function.comp_def,one_mul] using
      (e.hasSum_iff.mpr (schwartz_poisson_re L hi hv f))

theorem lattice_value_bound (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (hs : Separated r (L : Set (Space d))) {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    {x : Space d} (hx : x ∈ L) (hne : x ≠ 0) :
    ‖f x‖ + ‖𝓕 f x‖ ≤ (f 0).re - (𝓕 f 0).re := by
  classical
  let i : L := ⟨x,hx⟩
  have hn : i ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hu := sum_le_hasSum ({i,0} : Finset L) (by
    intro j hj
    have hne' : (j:Space d) ≠ 0 :=
      fun he => hj (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext he)))
    have hr : r ≤ ‖(j:Space d)‖ := by simpa using hs j.property L.zero_mem hne'
    exact neg_nonneg.mpr (sub_nonpos.mpr ((hf.tail _ hr).trans (hf.nonneg _))))
    (schwartz_poisson_re L hi hv f).neg
  rw [Finset.sum_insert (by simpa using hn : i ∉ ({0} : Finset L)),Finset.sum_singleton] at hu
  have hr : r ≤ ‖x‖ := by simpa using hs hx L.zero_mem hne
  have he : (((f x).re:ℝ):ℂ) = f x := by simpa [hf.real] using Complex.re_add_im (f x)
  have he' : (((𝓕 f x).re:ℝ):ℂ) = 𝓕 f x := by
    simpa [hf.realHat] using Complex.re_add_im (𝓕 f x)
  rw [← he,← he',Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (hf.tail x hr),abs_of_nonneg (hf.nonneg x)]
  change -((f x).re - (𝓕 f x).re) + -((f 0).re - (𝓕 f 0).re) ≤ -0 at hu
  linarith

theorem lattice_optimal_zero (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (hs : Separated r (L : Set (Space d))) {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    (hc : cost f = 1) {x : Space d} (hx : x ∈ L) (hne : x ≠ 0) :
    f x = 0 ∧ 𝓕 f x = 0 := by
  have hu := lattice_value_bound L hi hv hs hf hx hne
  have he : (f 0).re = (𝓕 f 0).re := (div_eq_one_iff_eq hf.pos.ne').mp hc
  rw [he, sub_self] at hu
  exact ⟨norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (𝓕 f x)]) (norm_nonneg _)),
    norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (f x)]) (norm_nonneg _))⟩

theorem lattice_difference_zero (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (hs : Separated r (L : Set (Space d))) (hl : LP d r = 1)
    {f : 𝓢(Space d, ℂ)} (hf : Feasible f r) (hc : cost f = LP d r)
    {x y : Space d} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    f (x-y) = 0 ∧ 𝓕 f (x-y) = 0 :=
  lattice_optimal_zero L hi hv hs hf (hc.trans hl) (L.sub_mem hx hy)
    (sub_ne_zero.mpr hne)

#print axioms lattice_enumeration
#print axioms lattice_positive_formula
#print axioms lattice_value_bound
#print axioms lattice_optimal_zero
#print axioms lattice_difference_zero
end Sharpness.Packing
