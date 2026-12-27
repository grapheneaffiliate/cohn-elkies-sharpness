import PerForm

/-! Dual approximants and integral half norms on both lattices for the same witness. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}

structure Data (P : Params) (f : Space d → ℂ) (X : Set (Space d)) (a b : ℝ) (N : ℕ) : Prop where
  ar : Arithmetic P f X
  approx : DualApprox P.r f
  primal : Form (hullZ X) a
  dualForm : Form (dual (hullZ X)) b
  hN : 0 < N
  prod : a*b = N

theorem data_of_equality (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)) (a b : ℝ) (N : ℕ),
      P.r = unitRadius d ∧ Data P f X a b N := by
  obtain ⟨hd',_,f,_,h,_,hg⟩ := equality_regular hd hr he
  have hu := unitRadius_pos d
  obtain ⟨Y,hy,ht⟩ := solid_spectral (by omega) hu hg.opt hg.approx.approx hg.family
  obtain ⟨P,L,hp,_,hL,hp'⟩ := from_regular hu hg
  have hw : Witness P f Y := ⟨by rw [hp];exact hg.normalized,by rw [hp];exact hg.opt,
    ⟨h.optimizer.contHat,radial_fourier h.optimizer.radial,h.support⟩,
    by rwa [hp],ht,L,hL,by rw [hp];exact hp'⟩
  obtain ⟨X,h₀,hX⟩ := hw.rooted
  have ha := arithmetic hX h₀
  let _ := hull_discrete hX h₀
  let _ := hull_lattice hX h₀
  obtain ⟨n,hn,hi⟩ := ha.integral
  have ht' := P.hr
  have hf := Form.from_integral (by positivity : 0 < P.r^2/n) hi
  obtain ⟨b,N,hb,hN,hpN⟩ := hf.duality
  exact ⟨hd',P,f,X,_,b,N,hp,ha,by rw [hp];exact hg.approx,hf,hb,hN,hpN⟩

theorem Data.motifs (h : Data P f X a b N) :
    ∃ M : ℕ, 0 < M ∧ N ∣ M ∧ ∀ n : ℕ, 0 < n → M ∣ n →
      ∃ s, Reps (mult (hullZ X) n) X s := by
  obtain ⟨m,hm,hp⟩ := h.ar.periodic
  refine ⟨N*m,Nat.mul_pos h.hN hm,dvd_mul_right _ _,fun n hn hmn => reps_mult h.ar hn ?_⟩
  have h' : m ∣ n := (dvd_mul_left m N).trans hmn
  obtain ⟨k,rfl⟩ := h'
  intro x hx
  rw [mul_comm,mul_smul]
  exact (periods X).smul_of_tower_mem k (hp _ hx)

#print axioms data_of_equality
#print axioms Data.motifs
end Sharpness.Packing.Periodic
