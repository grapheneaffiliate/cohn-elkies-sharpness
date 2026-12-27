import Sharpness.ThetaExact
import Sharpness.ThetaUVLaw
import Sharpness.CuspPrefix
import Sharpness.CENarrow

/-! The two-sided strict bound from finite coefficient data.
All analytic estimates and Fourier transformations are proved in the imports. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Sharpness.Packing.Asym
open ThetaFour ThetaParity

def profile (h : ℕ) (w : ℕ → ℝ) := evaluate h (rows h U V) (toUV h w)

theorem profile_coeff (h : ℕ) (w : ℕ → ℝ) :
    coeffs (homogeneous h w (U-V) (2*V)) = profile h w := by
  rw [homogeneous_toUV,coeffs_homogeneous]
  rfl

theorem profile_odd {h : ℕ} {w : ℕ → ℝ}
    (hod : ∀ i ≤ h, i%2 = 1 → toUV h w i = 0) :
    ∀ j, j%2 = 1 → profile h w j = 0 := by
  have sh := shell_rows h U_nonneg V_nonneg U_odd V_even
  intro j hj
  unfold profile evaluate
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases hio : i%2 = 1
  · rw [hod i hi' hio,zero_mul]
  · rw [sh.parity i hi' j (by omega),mul_zero]

structure Prefix (m n : ℕ) (p : ℕ → ℝ) (P : ℕ → ℤ) (a b : ℕ) (c : ℝ) : Prop where
  npos : 0 < n
  start : 0 < m
  range : m ≤ 2*n
  symm : ∀ i ≤ 2*n, p (2*n-i) = p i
  parity : ∀ i ≤ 2*n, i%2 = 1 → toUV (2*n) p i = 0
  one : P 0 = 1
  gap : ∀ j, 0 < j → j < m → P j = 0
  link : ∀ j ≤ 2*n, profile (2*n) p (2*j) = (P j : ℝ)
  num : 0 < a
  den : 0 < b
  bern : -(2 * (↑(2*(2*n):ℕ) : ℂ) / bernoulli (2*(2*n))) = (a:ℂ) / b
  test : 4 * Cusp.budget (2*n) a b P < a * (2*n+1)^(2*n-1)
  delta : c ≤ (a:ℝ)/b/2
  low : ∀ j ∈ Finset.Icc m (2*n), c*(j:ℝ)^(2*(2*n)-1) ≤ (P j:ℝ)

theorem Prefix.baseline {a b m n : ℕ} {c : ℝ} {p : ℕ → ℝ} {P : ℕ → ℤ}
    (q : Prefix m n p P a b c) :
    Baseline m (2*n) (rows (2*n) U V) (profile (2*n) p) (E n) c (960^n) := by
  have ho := profile_odd q.parity
  have eq (j : ℕ) : (homogeneous (2*n) p (U-V) (2*V)).coeff j =
      profile (2*n) p j := congrFun (profile_coeff _ _) j
  obtain ⟨G,hG⟩ := modular_series p q.symm (fun j => (eq _).trans (ho _ (by omega)))
  simp_rw [eq] at hG
  have hm := q.range
  have hn := q.npos
  refine ⟨q.start,?_,?_,ho,?_,?_⟩
  · simpa [q.one] using q.link 0 (Nat.zero_le _)
  · intro j hj hlt
    by_cases he : j%2 = 1
    · exact ho j he
    obtain ⟨k,rfl⟩ : ∃ k, j = 2*k := ⟨j/2,by omega⟩
    rw [q.link k (by omega),q.gap k (by omega) (by omega),Int.cast_zero]
  · exact Cusp.prefix_positive G (by omega) q.num q.den
      (p:=fun j => profile (2*n) p (2*j)) hG q.link q.one q.bern q.test q.delta q.low
  · intro j hj
    rw [show 2*(2*n) = 4*n by omega]
    exact evaluate_upper e4_identity hn (q.start.trans_le hj)

structure ThetaCertificate (d : ℕ) where
  n : ℕ
  dim : d = 4*(2*n)
  a : ℕ
  b : ℕ
  p : ℕ → ℝ
  P : ℕ → ℤ
  c : ℝ
  w : ℕ → ℝ
  first : ℝ
  second : ℝ
  H : ℝ
  K : ℝ
  base : Prefix (d/24+1) n p P a b c
  left : Correction (d/24+1) (2*n) (E n)
    (uvCorrection (2*n) w (toUV (2*n) p) first) c (960^n) first H
  right : Correction (d/24+1) (2*n) (E n)
    (uvCorrection (2*n) (reverseRow (2*n) w) (toUV (2*n) p) second) c (960^n) second K
  larger : first < second

theorem ThetaCertificate.strict {d : ℕ} (q : ThetaCertificate d) : 1 < LP d (radius d) := by
  have hn := q.base.npos
  have ht := uv_strict (h:=2*q.n) (by omega) (radius_pos d) (radius_sq d).le
    q.w (toUV (2*q.n) q.p) (E q.n) q.base.baseline q.left q.right q.larger
  rwa [← q.dim] at ht

theorem classification_via_prefix (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (geom : 5 ≤ d → d ≠ 8 → d ≠ 24 → density d (unitRadius d) = 1 →
      SmallEnergy d (unitRadius d))
    (finite : 8 ∣ d → 32 ≤ d → d ≤ 992 → Nonempty (ThetaCertificate d))
    (tests : d = 8 ∨ d = 24 → ApproachingTests d) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) :=
  classification_via_energy d hd r hr low geom
    (fun h₁ h₂ h₃ => (finite h₁ h₂ h₃).elim ThetaCertificate.strict) tests

#print axioms profile_coeff
#print axioms profile_odd
#print axioms Prefix.baseline
#print axioms ThetaCertificate.strict
#print axioms classification_via_prefix
end Sharpness.Packing.Asym
