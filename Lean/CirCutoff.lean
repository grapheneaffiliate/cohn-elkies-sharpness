import CirProgression

/-! The local-to-global theorem, including a progression through each nonzero existing value. -/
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

def Cutoff (d m : ℕ) : Prop :=
  ∀ {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
    {a b : ℝ} {n N T : ℕ} {X : Set (Space d)} {v : ℝ},
    Form L a → Form (dual L) b → a*b = N → N ∣ n → m ∣ n → 0 < n → T ∣ n^2 →
      Support L n X → Local L a n T X v → Progression X a (n^6) v

theorem cutoff_exists (hd : 5 ≤ d) : ∃ m : ℕ, 0 < m ∧ Cutoff d m := by
  obtain ⟨m,h⟩ := spheres hd
  refine ⟨m.factorial,Nat.factorial_pos _,?_⟩
  intro L hL hL' a b n N T X v hf hb he hN hm hn ht hs hl
  obtain ⟨x,hx,G,U,hG,hu,hv,hh⟩ := prepare hf hb he hN hn ht hs hl
  exact Local.progression_aux hs hx hG hn hu hv (h hh (clears_factorial hm))

theorem support_expand (hs : Support L n X) (hn : n ∣ q) : Support L q X :=
  ⟨hs.zero,hs.sub,fun _ hx _ hv => hs.shift_mult hx (mult_dvd L hn (mult_of_mem _ hv))⟩

theorem self_factor (hf : Form L a) (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ T : ℕ, 0 < T ∧ Bval a x x = T := by
  obtain ⟨i,hi⟩ := hf.integral x hx
  have hp : 0 < (i:ℝ) := by
    rw [← hi,Q]
    have := hf.pos
    have := norm_pos_iff.mpr h0
    positivity
  have hi' : 0 < i := by exact_mod_cast hp
  refine ⟨2*i.toNat,by omega,?_⟩
  rw [Bval,real_inner_self_eq_norm_sq,Nat.cast_mul,Nat.cast_ofNat,
    ← Int.cast_natCast,Int.toNat_of_nonneg hi'.le,← hi,Q]
  ring

theorem Cutoff.through [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : Cutoff d m) (hf : Form L a) (hb : Form (dual L) b)
    (he : a*b = N) (hN : N ∣ n) (hm : m ∣ n) (hn : 0 < n)
    (hs : Support L n X) (hx : x ∈ X) (h0 : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ n^6 ∣ k ∧ Progression X a k (Q a x) := by
  obtain ⟨T,hT,hx'⟩ := self_factor hf (hs.sub hx) h0
  have hd : n ∣ n*T := dvd_mul_right n T
  have ht : T ∣ (n*T)^2 := dvd_pow (dvd_mul_left _ _) (by decide)
  refine ⟨(n*T)^6,by positivity,pow_dvd_pow_of_dvd hd _,
    hc hf hb he (hN.trans hd) (hm.trans hd) (by positivity) ht (support_expand hs hd)
      ⟨x,hx,by rw [sub_self];exact multiple_zero _,x,hs.sub hx,?_⟩⟩
  intro k _ hh
  rw [hx',← Int.cast_natCast] at hh
  exact_mod_cast multiple_int.mp hh

#print axioms cutoff_exists
#print axioms self_factor
#print axioms Cutoff.through
end Sharpness.Packing.Periodic.Circle
