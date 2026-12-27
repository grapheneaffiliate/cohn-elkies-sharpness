import PerLift

/-! An integral pairing congruent to one along an isotropic direction at every positive modulus. -/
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

theorem merge_vectors (hc : n.Coprime m) (hx : x ∈ L) (hy : y ∈ L) :
    ∃ z ∈ L, z-x ∈ mult L n ∧ z-y ∈ mult L m := by
  obtain ⟨u,v,he⟩ := hc.isCoprime
  let z := x+(u*n) • (y-x)
  have hyx := L.sub_mem hy hx
  refine ⟨z,L.add_mem hx (L.smul_mem _ hyx),?_,?_⟩
  · rw [show z-x = (u*n) • (y-x) by dsimp [z];abel,mul_comm,mul_smul,
      Nat.cast_smul_eq_nsmul ℤ]
    exact mult_of_mem _ (L.smul_mem _ hyx)
  have hu : u*n = 1-v*m := eq_sub_of_add_eq he
  rw [show z-y = -(v*m) • (y-x) by dsimp [z];rw [hu,sub_smul,one_smul,neg_smul];abel,
    neg_smul,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul ℤ]
  exact (mult L m).neg_mem (mult_of_mem _ (L.smul_mem _ hyx))

theorem NullPair.merge (h : NullPair L a n) (h' : NullPair L a m) (hf : Form L a)
    (hc : n.Coprime m) : NullPair L a (n*m) := by
  obtain ⟨x,hx,y,hy,hq,hb⟩ := h
  obtain ⟨u,hu,v,hv,huq,hub⟩ := h'
  obtain ⟨z,hz,hzx,hzu⟩ := merge_vectors hc hx hu
  obtain ⟨w,hw,hwy,hwv⟩ := merge_vectors hc hy hv
  refine ⟨z,hz,w,hw,Multiple.coprime hc ?_ ?_,Multiple.coprime hc ?_ ?_⟩
  · simpa only [sub_add_cancel] using (hf.Q_diff hx hzx).add hq
  · simpa only [sub_add_cancel] using (hf.Q_diff hu hzu).add huq
  · simpa only [sub_add_sub_cancel] using (hf.B_diff hx hy hzx hwy).add hb
  simpa only [sub_add_sub_cancel] using (hf.B_diff hu hv hzu hwv).add hub

theorem Saturated.null_pair (h : Saturated L a) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 5 ≤ d) (n : ℕ) (hn : 0 < n) : NullPair L a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · subst n
      exact ⟨0,L.zero_mem,0,L.zero_mem,⟨0,by simp [Q]⟩,⟨-1,by simp [Bval]⟩⟩
    obtain ⟨ℓ,hp,m,rfl⟩ := Nat.exists_prime_and_dvd he
    have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hn
    have hml : m < ℓ*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    have hh := ih m hml hm
    by_cases hdm : ℓ ∣ m
    · exact (hh.lift h.1).weaken (Nat.mul_dvd_mul hdm (dvd_refl _))
    let _ : Fact ℓ.Prime := ⟨hp⟩
    exact (h.pair_prime hd ℓ).merge hh h.1 (hp.coprime_iff_not_dvd.mpr hdm)

#print axioms NullPair.merge
#print axioms Saturated.null_pair
end Sharpness.Packing.Periodic
