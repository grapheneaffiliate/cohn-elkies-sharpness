import Sharpness.Cyclic.Joined
import Sharpness.Slices
import Sharpness.MotifExample

/-!
# Two gap bounds for a finite periodic motif

The sole input is a nonempty set. Both expansions, order maxima, the
choice of units and equality cases are consequences of this input.
-/
set_option autoImplicit false
namespace Sharpness.Motif
open Sharpness.Cyclic
variable {n d : ℕ} [NeZero n]

def Peak (A : ZMod n → ZMod n → Tail n d → ℝ) (D E : ℕ) : Prop :=
  (∀ x y z, A x y z ≠ 0 → addOrderOf x ≤ D) ∧
  ∃ (x : ZMod n) (z : Tail n d) (u : (ZMod n)ˣ),
    addOrderOf x = D ∧ x = ((n/D : ℕ) : ZMod n) * ↑u ∧
    (∃ y, A x y z ≠ 0) ∧
    ∀ v : (ZMod n)ˣ, GapResult (fun y : ZMod n => A x (↑v * y) z) E

theorem peak_of_dft {D E : ℕ} (A : ZMod n → ZMod n → Tail n d → ℝ)
    (ha : ∀ x y z, 0 ≤ A x y z) (he : 0 < E) (hen : E ∣ n)
    (hm : ∀ x y z, (A x y z : ℂ) ≠ 0 → addOrderOf x ≤ D)
    (hs : ∃ x z, addOrderOf x = D ∧ (∃ y, (A x y z : ℂ) ≠ 0) ∧
      ∀ k, E < addOrderOf k → ZMod.dft (fun y => (A x y z : ℂ)) k = 0) :
    Peak A D E := by
  obtain ⟨x, z, hx, ⟨y, hy⟩, ho⟩ := hs
  obtain ⟨u, hu⟩ := lift_order x
  rw [hx] at hu
  have hn : ∃ y, A x y z ≠ 0 := ⟨y, Complex.ofReal_ne_zero.mp hy⟩
  refine ⟨fun i j t h => hm i j t (Complex.ofReal_ne_zero.mpr h),
    x, z, u, hx, hu, hn, cyclic he hen (fun j => ha x j z) hn ?_⟩
  exact fun k h => le_of_not_gt fun hk => h (ho k hk)

def Paired (S : Finset (H n d)) : Prop :=
  ∃ D E : ℕ, 0 < D ∧ 0 < E ∧ D ∣ n ∧ E ∣ n ∧
    Peak (fun x y z => correlation S (x,y,z)) D E ∧
    Peak (fun η ξ ζ => spectrum ZMod.stdAddChar S (ξ,η,ζ)) E D ∧
    (2 * (n : ℝ) * E / D) * (2 * (D : ℝ) / (n * (E : ℝ))) = 4

theorem paired {S : Finset (H n d)} (hS : S.Nonempty) : Paired S := by
  let χ : AddChar (ZMod n) ℂ := ZMod.stdAddChar
  let A := fun (x y : ZMod n) (z : Tail n d) => (correlation S (x,y,z) : ℂ)
  let B := fun (ξ η : ZMod n) (ζ : Tail n d) => (spectrum χ S (ξ,η,ζ) : ℂ)
  obtain ⟨ha, hb⟩ := origins_pos χ hS
  obtain ⟨D, E, hd, he, hdn, hen, ma, mb, sa, sb⟩ :=
    Slices.twoSlicesExist A B (invFactor χ) (fwdFactor χ)
      (grouped_inverse χ ZMod.injective_stdAddChar S) (grouped_forward χ S)
      ⟨0, 0, 0, Complex.ofReal_ne_zero.mpr ha.ne'⟩
      ⟨0, 0, 0, Complex.ofReal_ne_zero.mpr hb.ne'⟩
  refine ⟨D, E, hd, he, hdn, hen,
    peak_of_dft _ (fun _ _ _ => correlation_nonneg S _) he hen ma sa,
    peak_of_dft _ (fun _ _ _ => spectrum_nonneg χ S _) hd hdn
      (fun η ξ ζ => mb ξ η ζ) sb, ?_⟩
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  field_simp
  ring

theorem paired_sample : Paired sample :=
  paired (Finset.card_pos.mp (by rw [sample_card]; decide))

#print axioms peak_of_dft
#print axioms paired
#print axioms paired_sample
end Sharpness.Motif
