import Sharpness.AsymPoisson
import Sharpness.ExPoissonShells
import Sharpness.ExEight

/-!
# Origin terms, even-lattice coefficients and a strict witness

At dilation 1/√2 the eight-dimensional lattice yields physical squared
lengths n, dual squared lengths 4n, and a frequency origin of mass 16.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped Real
noncomputable section
namespace Sharpness.Packing.Asym

variable {d : ℕ} {ι : Type*} {m : ι → ℕ} {n : ℕ}

theorem mass_singleton (w : ι → ℝ) (a : ι) (h : ∀ i, m i = n ↔ i = a) :
    mass m w n = w a := by
  let b : m ⁻¹' {n} := ⟨a,(h a).mpr rfl⟩
  rw [mass,tsum_eq_single b]
  intro i hi
  exact (hi (Subtype.ext ((h i).mp i.property))).elim

theorem mass_empty (w : ι → ℝ) (h : ∀ i, m i ≠ n) : mass m w n = 0 := by
  have hz : ∀ i : m ⁻¹' {n}, w i = 0 := fun i => (h i i.property).elim
  simp only [mass,hz,tsum_zero]

variable (L : Submodule ℤ (Space d))

theorem frequency_origin {n : L → ℕ} (u : ℝ) (x : Space d)
    (h : ∀ z, n z = 0 ↔ z = 0) :
    mass n (frequency L u x) 0 = (u^d)⁻¹ := by
  rw [mass_singleton _ 0 h]
  simp [frequency]

variable [DiscreteTopology L]

theorem even_mass {m : L → ℕ} (hm : ∀ z : L, ‖(z:Space d)‖^2 = 2*m z)
    (c : ℝ) (n : ℕ) : mass m (fun _ => c) n = c * shellCoeff L n := by
  have hfiber : m ⁻¹' {n} = thetaShell L n := by
    ext z
    change m z = n ↔ ‖(z : Space d)‖^2 = 2*n
    rw [hm z]
    simp
  unfold mass
  rw [hfiber]
  let _ := (theta_shell_finite L n).fintype
  simp [tsum_fintype, shellCoeff, Nat.card_eq_fintype_card, mul_comm]

variable [IsZLattice ℝ L] {e : Space d} {u : ℝ}

theorem even_dilation (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (he : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = 2*n) (hu : 0 < u) (he' : ‖e‖ = 1) :
    Formula (shellCoeff L) (fun n => (u^d)⁻¹ * shellCoeff L n)
      (fun n => u • shellVector e n) (fun n => u⁻¹ • shellVector e n) := by
  choose m hm using fun z : L => he z z.property
  have hh (a : ℝ) (z : L) :
      ‖a • (z:Space d)‖^2 = ‖a • shellVector e (m z)‖^2 := by
    rw [norm_smul, norm_smul, shellVector_norm_eq he' (hm z)]
  have h := shifted_formula L hi hv (p := fun n => u • shellVector e n)
    (q := fun n => u⁻¹ • shellVector e n) 0 hu m m
    (fun z => by simpa only [add_zero] using hh u z) (hh _)
  have ha : mass m (fun _ => 1) = shellCoeff L := by
    funext n
    rw [even_mass L hm,one_mul]
  have hb : mass m (frequency L u 0) = fun n => (u^d)⁻¹ * shellCoeff L n := by
    have hz : frequency L u 0 = fun _ => (u^d)⁻¹ := by funext z; simp [frequency]
    rw [hz]
    exact funext (even_mass L hm _)
  rwa [ha,hb] at h

theorem eight_witness : 1 + 15 ≤ LP 8 1 := by
  let b := EuclideanSpace.basisFun (Fin 8) ℝ
  let e : Space 8 := b 0
  have he : ‖e‖ = 1 := b.norm_eq_one _
  let a := (Real.sqrt 2)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have h := even_dilation Eight.lattice Eight.integral Eight.volume_one Eight.even_norm ha he
  refine h.bound one_pos (by simp [shellVector]) (by simp [shellVector])
    (shellCoeff_zero _) ?_ (fun _ _ => Nat.cast_nonneg _) ?_ ?_
  · rw [shellCoeff_zero,mul_one]
    unfold a
    rw [inv_pow, inv_inv, show 8 = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  · intro n _
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _)) (Nat.cast_nonneg _)
  · intro n hn _
    rw [norm_smul,Real.norm_of_nonneg ha.le,shellVector_norm he]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    change 1 ≤ (Real.sqrt 2)⁻¹ * _
    rw [← div_eq_inv_mul,one_le_div (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)

#print axioms mass_singleton
#print axioms mass_empty
#print axioms frequency_origin
#print axioms even_mass
#print axioms even_dilation
#print axioms eight_witness
end Sharpness.Packing.Asym
