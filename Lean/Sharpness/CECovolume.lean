import Sharpness.Packing
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Integral Euclidean lattices have positive integer squared covolume
-/

set_option autoImplicit false
open MeasureTheory Module ZSpan
namespace Sharpness.Packing

variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem covolume_sq_det (b : Basis (Fin d) ℤ L) :
    (ZLattice.covolume L volume)^2 =
      (Matrix.of (fun i j => inner ℝ ((b i : L) : Space d) ((b j : L) : Space d))).det := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let v : Fin d → Space d := Subtype.val ∘ b
  have hvol : volume.real (fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, e.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  have hm : e.toBasis.toMatrix v = Matrix.of (fun i j => e.repr (v j) i) := by
    ext i j
    exact e.coe_toBasis_repr_apply _ _
  change (ZLattice.covolume L volume)^2 = (Matrix.gram ℝ v).det
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b e.toBasis,
      hvol, mul_one, sq_abs, Basis.det_apply, Matrix.gram_eq_conjTranspose_mul e,
      Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]
  rw [show (Subtype.val ∘ b) = v from rfl, hm]

#print axioms covolume_sq_det

theorem integral_gram_det
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, inner ℝ x y = (m : ℝ))
    (b : Basis (Fin d) ℤ L) :
    ∃ A : Matrix (Fin d) (Fin d) ℤ,
      (∀ i j, inner ℝ ((b i : L) : Space d) ((b j : L) : Space d) = (A i j : ℝ)) ∧
      (ZLattice.covolume L volume)^2 = (A.det : ℝ) := by
  choose a ha using fun i j => h (b i) (b i).property (b j) (b j).property
  let A := Matrix.of a
  refine ⟨A,ha,?_⟩
  rw [covolume_sq_det L b]
  change _ = (Int.castRingHom ℝ) A.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact ha i j

theorem covolume_sq_integer
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, inner ℝ x y = (m : ℝ)) :
    ∃ n : ℤ, 0 < n ∧ (ZLattice.covolume L volume)^2 = (n : ℝ) := by
  have hd : finrank ℤ L = d := by rw [ZLattice.rank ℝ L]; simp [Space]
  obtain ⟨A,_,ha⟩ := integral_gram_det L h (finBasisOfFinrankEq ℤ L hd)
  have hp : (0 : ℝ) < (A.det : ℝ) := ha ▸ sq_pos_of_pos (ZLattice.covolume_pos L volume)
  exact ⟨A.det, by exact_mod_cast hp, ha⟩

theorem covolume_ge_one
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, inner ℝ x y = (m : ℝ)) :
    1 ≤ ZLattice.covolume L volume := by
  obtain ⟨n,hn,he⟩ := covolume_sq_integer L h
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [ZLattice.covolume_pos L volume]

theorem covolume_eq_one_of_lt_sqrt_two
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, inner ℝ x y = (m : ℝ))
    (hu : ZLattice.covolume L volume < Real.sqrt 2) :
    ZLattice.covolume L volume = 1 := by
  obtain ⟨n,hn,he⟩ := covolume_sq_integer L h
  have hp := ZLattice.covolume_pos L volume
  have hn2 : (n : ℝ) < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hn' : n < 2 := by exact_mod_cast hn2
  rw [show n = 1 by omega, Int.cast_one] at he
  nlinarith

#print axioms integral_gram_det
#print axioms covolume_sq_integer
#print axioms covolume_ge_one
#print axioms covolume_eq_one_of_lt_sqrt_two

end Sharpness.Packing
