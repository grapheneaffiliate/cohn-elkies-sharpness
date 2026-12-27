import Sharpness.ThetaModular
import Sharpness.ThetaE4

/-! Even polynomial combinations of two theta series that exchange
under inversion give level-one modular forms. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open UpperHalfPlane Finset
open scoped MatrixGroups
namespace Sharpness.Packing.Asym
variable {n h : ℕ} {X Y : PowerSeries ℝ} {f g : ℂ → ℂ}

theorem poly_scale (w : ℕ → ℝ) (h : ℕ) (a x y : ℂ) :
    poly h w (a*x) (a*y) = a^h * poly h w x y := by
  rw [poly,poly,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ h := Nat.le_of_lt_succ (mem_range.mp hi)
  have ha : a^(h-i) * a^i = a^h := by rw [← pow_add,Nat.sub_add_cancel hi']
  rw [mul_pow,mul_pow]
  calc
    _ = (a^(h-i) * a^i) * (w i * x^(h-i)*y^i) := by ring
    _ = _ := by rw [ha]

theorem poly_reverse (w : ℕ → ℝ) (h : ℕ) (x y : ℂ) :
    poly h w y x = poly h (fun i => w (h-i)) x y := by
  unfold poly
  rw [← sum_range_reflect (fun i => (w i:ℂ)*y^(h-i)*x^i) (h+1)]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show h+1-1-i = h-i by omega,show h-(h-i) = i by omega]
  ring

theorem modular_poly (w : ℕ → ℝ) (hx : Expansion X f) (hy : Expansion Y g)
    (hf : ∀ z : ℂ, 0 < z.im → f (-1/z) = -z^2 * g z)
    (hg : ∀ z : ℂ, 0 < z.im → g (-1/z) = -z^2 * f z)
    (hs : ∀ i ≤ 2*n, w (2*n-i) = w i)
    (ho : ∀ j : ℕ, (homogeneous (2*n) w X Y).coeff (2*j+1) = 0) :
    ∃ G : ModularForm 𝒮ℒ (↑(2*(2*n):ℕ)),
      ∀ j : ℕ, (qExpansion 1 G).coeff j =
        ((homogeneous (2*n) w X Y).coeff (2*j) : ℂ) := by
  let funZ (z : ℂ) := poly (2*n) w (f z) (g z)
  have ha : Expansion (homogeneous (2*n) w X Y) funZ :=
    fun z hz => (hx z hz).poly (hy z hz) w (2*n)
  have hb : ∀ z : ℂ, 0 < z.im → funZ (-1/z) = z^(2*(2*n)) * funZ z := by
    intro z hz
    unfold funZ
    rw [hf z hz,hg z hz,poly_scale,poly_reverse,
      show (-z^2)^(2*n) = z^(2*(2*n)) by rw [pow_mul,neg_sq,← pow_mul,← pow_mul]]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [hs i (Nat.le_of_lt_succ (mem_range.mp hi))]
  obtain ⟨G,hG⟩ := ha.modular ho hb
  refine ⟨G,ThetaE4.coeff_of_expansion G ho ?_⟩
  intro z
  rw [hG]
  exact ha _ z.im_pos

#print axioms poly_scale
#print axioms poly_reverse
#print axioms modular_poly
end Sharpness.Packing.Asym
