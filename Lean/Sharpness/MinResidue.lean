import Sharpness.RamInfinite
import Mathlib.RingTheory.PowerSeries.Derivative

/-! An Euler derivative functional that annihilates the level-one basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Sharpness.Minimum
open PowerSeries
local notation "P" => PowerSeries ℂ

def eul (g : P) : P := X * PowerSeries.derivative g

theorem eul_coeff (g : P) (n : ℕ) : coeff n (eul g) = n * coeff n g := by
  cases n with
  | zero => simp [eul,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [eul,coeff_succ_X_mul,coeff_derivative]
    push_cast
    ring

theorem eul_mul (f g : P) : eul (f*g) = eul f * g + f * eul g := by
  simp only [eul,Derivation.leibniz,smul_eq_mul]
  ring

theorem eul_pow (g : P) (n : ℕ) : eul (g^n) = n * g^(n-1) * eul g := by
  rw [eul,derivative_pow,eul]
  ring

theorem eul_pow_mul (g : P) (n : ℕ) : eul (g^n)*g = n * g^n * eul g := by
  cases n with
  | zero => rw [eul_pow]; simp
  | succ n =>
    rw [eul_pow,Nat.succ_sub_one,pow_succ]
    ring

theorem eigen_pow {A E : P} (ha : eul A = E*A) (i : ℕ) :
    eul (A^i) = i * A^i * E := by
  cases i with
  | zero => rw [eul_pow]; simp
  | succ i =>
    rw [eul_pow,Nat.succ_sub_one,pow_succ,ha]
    ring

def J (F V : P) (m s h : ℕ) (W : P) :=
  (eul W * F - (m:P) * W * eul F) * F^h * V^s

theorem basis_J (F : P) {A E V : P} (ha : eul A = E*A) (hav : A*V = X)
    {i u h m s j : ℕ} (hm : m = u+3*i) (hs : s = j+i) (he : u+h = 3*j-1) :
    J F V m s h (F^u * A^i) =
      X^i * ((i:P) * (F^(3*j-1) * V^j * (F*E - 3*eul F))) := by
  rw [J,hm,hs,eul_mul,eigen_pow ha,pow_add V,← he,pow_add F,← hav,mul_pow]
  push_cast
  linear_combination A^i * F^h * (V^j*V^i) * eul_pow_mul F u

theorem weight_identity (F : P) {E V : P} (hv : eul V = (1-E)*V) (j : ℕ) (hj : 0 < j) :
    (j:P) * (F^(3*j-1) * V^j * (F*E - 3*eul F)) =
      (j:P) * (F^(3*j)*V^j) - eul (F^(3*j)*V^j) := by
  rw [eul_mul, eigen_pow hv, eul_pow]
  have hp : F^(3*j) = F^(3*j-1)*F := (pow_sub_one_mul (n:=3*j) (by omega) F).symm
  rw [hp]
  push_cast
  ring

theorem vanish_coeff (F : P) {E V : P} (hv : eul V = (1-E)*V) (j : ℕ) (hj : 0 < j) :
    coeff j (F^(3*j-1) * V^j * (F*E - 3*eul F)) = 0 := by
  have h := congrArg (coeff j) (weight_identity F hv j hj)
  rw [coeff_natCast_mul,map_sub,coeff_natCast_mul,eul_coeff,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hj.ne')

theorem vanish_span {F A E V : P} (ha : eul A = E*A) (hav : A*V = X)
    (hv : eul V = (1-E)*V) {m : ℕ} {W : P}
    (hw : W ∈ Submodule.span ℂ (Set.range
      (fun i : Fin (m/3+1) => F^(m-3*i.val)*A^i.val))) :
    coeff (m/3+1) (J F V m (m/3+1) (3*(m/3+1)-m-1) W) = 0 := by
  induction hw using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    let j := m/3+1-i.val
    have hj : 0 < j := by unfold j; omega
    have hs : m/3+1 = j+i.val := by unfold j;omega
    rw [basis_J F ha hav (by omega) hs (by unfold j;omega)]
    rw [coeff_X_pow_mul',ite_eq_left (by omega),coeff_natCast_mul,vanish_coeff F hv j hj,mul_zero]
  | zero => simp [J,eul]
  | add x y _ _ hx hy =>
    have eq (h s : ℕ) : J F V m s h (x+y) = J F V m s h x + J F V m s h y := by
      simp only [J,eul,map_add]
      ring
    rw [eq,map_add,hx,hy,zero_add]
  | smul a x _ hx =>
    have eq (h s : ℕ) : J F V m s h (a • x) = a • J F V m s h x := by
      have em : eul (a • x) = a • eul x := by
        ext n
        rw [eul_coeff,coeff_smul,coeff_smul,eul_coeff,smul_eq_mul,smul_eq_mul]
        ring
      simp only [J,em,smul_mul_assoc,mul_smul_comm,← smul_sub]
    rw [eq,coeff_smul,hx,smul_zero]

#print axioms eul_coeff
#print axioms basis_J
#print axioms weight_identity
#print axioms vanish_span

end Sharpness.Minimum
