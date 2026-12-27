import CirAlternative

/-! The square-gap alternatives for both members of the actual integrable Fourier pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

def ShortPair (f : Space d → ℂ) :=
  ∃ A B D E : ℝ, 0 < A ∧ 0 < B ∧ A*B = 4 ∧
    Pattern (ShellZero f) A D ∧ Pattern (ShellZero (𝓕 f)) B E ∧ (D < A ∨ E < B)

variable {E D : ℕ} [NeZero n]

theorem pair_zeros (ha : Ambient P f X L a b N) (hr : Reps (mult L n) X s) :
    (∀ y ∈ differences X, y ≠ 0 → f y = 0) ∧
    (∀ y ∈ live L s n, y ≠ 0 → 𝓕 f (part n y) = 0) := by
  let _ := ha.discrete
  let _ := ha.full
  constructor
  · rintro _ ⟨x,hx,y,hy,rfl⟩ hn
    exact ha.ar.witness.zeros hx hy (sub_ne_zero.mp hn)
  intro y hy hn
  refine active_zero hr ha.ar.witness (live_iff.mp hy) fun h => hn ?_
  rw [← nat_part (n:=n) y,h,smul_zero]

theorem scale_step (a : ℝ) (T E : ℕ) :
    (2/a) * (↑(T*E):ℝ) = step a T E := by
  rw [step,Nat.cast_mul,div_mul_eq_mul_div]

theorem paired_result (ha : Ambient P f X L a b N) (hp : P.r = unitRadius d)
    (hr : Reps (mult L n) X s) (hd : 0 < d) (hN : N ∣ n)
    (hc : Cutoff d m) (hm : m ∣ n) (hg : MeshPair X s L a b N n T E U D) :
    (d = 8 ∨ d = 24) ∨ ShortPair f := by
  let _ := ha.discrete
  let _ := ha.full
  have h₁ := hr.space_support ha.inc ha.ar.rooted
  have h₂ := hr.freq_support ha.inc ha.ar.rooted
  have h₃ : Form (dual (dual L)) a := by rw [dual_dual];exact ha.form
  obtain ⟨p,hp',hx⟩ := hc.alternative hd ha.form ha.dualForm ha.prod hN hm h₁ hg.physical
  obtain ⟨q,hq',hy⟩ := hc.alternative hd ha.dualForm h₃ ((mul_comm _ _).trans ha.prod) hN hm h₂
    hg.spectral
  have hs : p < (↑(T*E):ℝ) ∨ q < (↑(U*D):ℝ) ∨ (d = 8 ∨ d = 24) := by
    rcases hx with hx|hx
    · exact .inl hx
    rcases hy with hy|hy
    · exact .inr (.inl hy)
    exact .inr (.inr (hg.dimensions ha hr hd hp hx hy))
  obtain ⟨hf,hg'⟩ := pair_zeros ha hr
  obtain ⟨hA,hB,hAB⟩ := hg.balance ha.form.pos ha.dualForm.pos ha.prod
  have hfa := ha.form.pos
  have hfb := ha.dualForm.pos
  have hn := NeZero.pos n
  have h₄ : 0 < 2/a := by positivity
  have h₅ : 0 < 2/(b*n^2) := by positivity
  have hu := hp'.scale h₄ (fun _ => actual_zero hfa hf)
  have hv := hq'.scale h₅ (fun _ => reciprocal_zero hfb hg')
  rw [scale_step] at hu hv
  by_cases dim : d = 8 ∨ d = 24
  · exact .inl dim
  refine .inr ⟨_,_,_,_,hA,hB,hAB,hu,hv,?_⟩
  rw [← scale_step,← scale_step]
  exact hs.elim (fun h => .inl (mul_lt_mul_of_pos_left h h₄)) fun h =>
    .inr (mul_lt_mul_of_pos_left (h.resolve_right dim) h₅)

#print axioms pair_zeros
#print axioms paired_result
end Sharpness.Packing.Periodic.Circle
