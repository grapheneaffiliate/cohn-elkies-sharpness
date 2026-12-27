import CirShort

/-! The exact arithmetic dichotomy for a support with the cyclic mesh property. -/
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

variable {E : ℕ}

theorem Cutoff.alternative [DiscreteTopology L] [IsZLattice ℝ L] [NeZero n]
    (hc : Cutoff d m) (hd : 0 < d) (hf : Form L a) (hb : Form (dual L) b)
    (he : a*b = N) (hN : N ∣ n) (hm : m ∣ n)
    (hs : Support L n X) (hl : LocalMesh L a n T E X) :
    ∃ D : ℝ, Pattern (Hit X a) (↑(T*E)) D ∧
      (D < (↑(T*E):ℝ) ∨ ∀ y ∈ X, Multiple (T*E) (Q a y)) := by
  obtain ⟨c,F,h0,hg,hh⟩ := hc.mesh hf hb he hN hm hs hl
  obtain ⟨hT,ht,hE,he',_⟩ := hl
  rcases cyclic_options h0 he' hg with hp|hp
  · have h := phase_hits hh hp (C:=c) rfl
    have hq := Nat.mul_pos hT hE
    by_cases hz : ∀ y ∈ X, y ≠ 0 → Multiple (T*E) (Q a y-c)
    · exact ⟨_,h.basic hq,.inr (phase_zero hd hq (NeZero.pos n) hs hf hz)⟩
    push Not at hz
    obtain ⟨y,hy,hz,h₁⟩ := hz
    obtain ⟨k,hk,hk',h₂⟩ := hc.through hf hb he hN hm (NeZero.pos n) hs hy hz
    have hd' : T*E ∣ k := by
      apply Dvd.dvd.trans _ hk'
      have h₃ : T*E ∣ n^3 := Nat.mul_dvd_mul ht he'
      exact h₃.trans (pow_dvd_pow n (by decide))
    obtain ⟨D,hD,hp⟩ := h.insert hq hk hd' h₂ h₁
    exact ⟨D,hp,.inl hD⟩
  obtain ⟨D,hD,hp⟩ := short_mesh hT h0 hp hh
  exact ⟨D,hp,.inl hD⟩

def ShellZero (f : Space d → ℂ) (r : ℝ) := ∃ x : Space d, ‖x‖^2 = r ∧ f x = 0

theorem ShellZero.all (hz : ShellZero f r) (hf : Function.IsRadial f) (hx : ‖x‖^2 = r) :
    f x = 0 := by
  obtain ⟨y,hy,hy'⟩ := hz
  exact (hf (by nlinarith [norm_nonneg x,norm_nonneg y] : ‖x‖ = ‖y‖)).trans hy'

theorem actual_zero (ha : 0 < a) (he : ∀ y ∈ X, y ≠ 0 → f y = 0)
    (hr : 0 < r) (hh : Hit X a r) : ShellZero f (2/a*r) := by
  obtain ⟨y,hy,rfl⟩ := hh
  refine ⟨y,?_,he _ hy ?_⟩
  · rw [Q];field_simp
  intro h
  simp [Q,h] at hr

theorem reciprocal_zero [NeZero n] (hb : 0 < b)
    (he : ∀ y ∈ Y, y ≠ 0 → g (part n y) = 0) (hr : 0 < r)
    (hh : Hit Y b r) : ShellZero g (2/(b*n^2)*r) := by
  obtain ⟨y,hy,rfl⟩ := hh
  refine ⟨part n y,?_,he _ hy ?_⟩
  · have := NeZero.pos n
    rw [part,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),Q]
    field_simp
  intro h
  simp [Q,h] at hr

#print axioms Cutoff.alternative
#print axioms ShellZero.all
#print axioms actual_zero
#print axioms reciprocal_zero
end Sharpness.Packing.Periodic.Circle
