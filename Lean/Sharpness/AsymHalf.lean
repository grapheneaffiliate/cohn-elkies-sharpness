import Sharpness.AsymPoisson

/-!
# Level two from half-lattice shifts

For Q(z) = ‖z‖²/2, the translate (2L+v)/√2 has shell index Q(2z+v).
The frequency index is Q(z) and the phase reduces to (−1)^⟪z,v⟫.
A final bound uses only the resulting two coefficient sequences.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped RealInnerProductSpace Real
noncomputable section
namespace Sharpness.Packing.Asym

variable {d : ℕ} {e : Space d} {A B : ℕ → ℝ}

def integerShell (e : Space d) (n : ℕ) : Space d := Real.sqrt n • e

theorem integerShell_norm (he : ‖e‖ = 1) (n : ℕ) :
    ‖integerShell e n‖^2 = (n : ℝ) := by
  rw [integerShell,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),he,mul_one,
    Real.sq_sqrt (Nat.cast_nonneg n)]

theorem Formula.integer_bound (h : Formula A B (integerShell e) (integerShell e))
    (he : ‖e‖ = 1) {r δ : ℝ} (hr : 0 < r)
    (ha : A 0 = 1) (hb : B 0 = 1 + δ)
    (phys : ∀ n, n ≠ 0 → 0 ≤ A n)
    (spec : ∀ n, n ≠ 0 → 0 ≤ B n)
    (gap : ∀ n : ℕ, n ≠ 0 → (n:ℝ) < r^2 → A n = 0) :
    1 + δ ≤ LP d r := by
  have hz : integerShell e 0 = 0 := by simp [integerShell]
  refine h.bound hr hz hz ha hb phys spec ?_
  intro n hn hA
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [integerShell_norm he]
  exact le_of_not_gt fun hlt => hA (gap n hn hlt)

variable {L : Submodule ℤ (Space d)}

/-- Integer pairing used only for parity. -/
def pairing (hi : IntegralHull L) (z v : L) : ℤ :=
  (hi _ z.property _ v.property).choose

theorem pairing_eq (hi : IntegralHull L) (z v : L) :
    ⟪(z:Space d),(v:Space d)⟫ = pairing hi z v :=
  (hi _ z.property _ v.property).choose_spec

def cosetCount (Q : L → ℕ) (v : L) : ℕ → ℝ :=
  mass (fun z : L => Q (z+z+v)) (fun _ => 1)

def paritySum (hi : IntegralHull L) (Q : L → ℕ) (v : L) : ℕ → ℝ :=
  mass Q (fun z => (-1 : ℝ) ^ pairing hi z v)

theorem half_frequency (hi : IntegralHull L) (v z : L) :
    frequency L (Real.sqrt 2) ((1/2:ℝ) • (v:Space d)) z =
      ((Real.sqrt 2)^d)⁻¹ * (-1 : ℝ) ^ pairing hi z v := by
  rw [frequency,real_inner_smul_right,pairing_eq hi z v,
    show 2*π*((1/2:ℝ)*(pairing hi z v:ℝ)) = (pairing hi z v:ℝ)*π by ring,
    Real.cos_int_mul_pi]

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem half_shift (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (Q : L → ℕ) (hQ : ∀ z : L, ‖(z:Space d)‖^2 = 2*Q z) (he : ‖e‖ = 1) (v : L) :
    Formula (cosetCount Q v) (fun n => ((Real.sqrt 2)^d)⁻¹ * paritySum hi Q v n)
      (integerShell e) (integerShell e) := by
  have hn (z : L) : ‖(Real.sqrt 2)⁻¹ • (z:Space d)‖^2 = ‖integerShell e (Q z)‖^2 := by
    rw [integerShell_norm he, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
        inv_pow, Real.sq_sqrt (by norm_num), hQ]
    ring
  have hm (z : L) : ‖Real.sqrt 2 • ((z:Space d)+(1/2:ℝ) • (v:Space d))‖^2 =
      ‖integerShell e (Q (z+z+v))‖^2 := by
    rw [← hn (z+z+v), Submodule.coe_add,Submodule.coe_add]
    have hsum : (z:Space d)+(z:Space d)+(v:Space d) =
        (2:ℝ) • ((z:Space d)+(1/2:ℝ) • (v:Space d)) := by
      rw [smul_add, smul_smul, two_smul]
      norm_num
    rw [hsum,smul_smul,show (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 by
      rw [← div_eq_inv_mul,div_eq_iff (by positivity),← sq,Real.sq_sqrt (by norm_num)]]
  have h := shifted_formula L hi hv ((1/2:ℝ) • (v:Space d)) (by positivity : 0 < Real.sqrt 2)
    (fun z => Q (z+z+v)) Q hm hn
  have hh : mass Q (frequency L (Real.sqrt 2) ((1/2:ℝ) • (v:Space d))) =
      fun n => ((Real.sqrt 2)^d)⁻¹ * paritySum hi Q v n := by
    funext n
    unfold paritySum mass
    simp only [half_frequency hi v,tsum_mul_left]
  rw [hh] at h
  exact h

theorem half_linear (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (Q : L → ℕ) (hQ : ∀ z : L, ‖(z:Space d)‖^2 = 2*Q z) (he : ‖e‖ = 1)
    {α : Type*} (s : Finset α) (w : α → ℝ) (v : α → L) :
    Formula (fun n => ∑ i ∈ s, w i * cosetCount Q (v i) n)
      (fun n => ∑ i ∈ s, w i * (((Real.sqrt 2)^d)⁻¹ * paritySum hi Q (v i) n))
      (integerShell e) (integerShell e) :=
  linear s w _ _ (fun i _ => half_shift hi hv Q hQ he (v i))

#print axioms Formula.integer_bound
#print axioms pairing_eq
#print axioms half_frequency
#print axioms half_shift
#print axioms half_linear
end Sharpness.Packing.Asym
