import CirSplits

/-! Off-grid values supply a strict first gap in each block. A globally translated phase is forced to vanish. -/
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

theorem DensePhase.insert {c : ℤ} (h : DensePhase X a q c) (hq : 0 < q)
    (hk : 0 < K) (hd : q ∣ K) (hp : Progression X a K v) (hv : ¬ Multiple q (v-c)) :
    ∃ D : ℝ, D < q ∧ Pattern (Hit X a) q D := by
  obtain ⟨D,hD,hqD,ho⟩ := offset hq hv
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Filter.Eventually.and h hp.hits)
  obtain ⟨u,hu,ht⟩ := above_mod hk (v-D) (max b 0)
  have hu' := (le_max_right b 0).trans_lt hu
  have hbu := (le_max_left b 0).trans hu.le
  have h₁ : Multiple K (u+D-v) := by rwa [show u+D-v = u-(v-D) by ring]
  have h₂ : Multiple q (u-c) := by
    convert (ht.weaken hd).add ho using 1
    ring
  obtain ⟨k,hk'⟩ := hd
  refine ⟨D,hqD,split_pattern (H:=K) hu' hD hqD (show 0 < k by
    by_contra! hh;rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hk';omega)
    (by exact_mod_cast hk') ?_ ?_⟩
  · intro i
    apply (hb _ (le_add_of_le_of_nonneg hbu (by positivity))).1
    rw [add_sub_right_comm]
    exact h₂.add ⟨i,by rw [Int.cast_natCast]⟩
  intro i
  have hi : 0 ≤ (K:ℝ)*i := by positivity
  apply (hb _ (by linarith)).2
  rw [show u+K*(i:ℝ)+D-v = u+D-v+K*i by ring]
  exact h₁.add ⟨i,by rw [Int.cast_natCast]⟩

theorem phase_zero {c : ℤ} [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 0 < d) (hq : 0 < q) (hn : 0 < n) (hs : Support L n X) (hf : Form L a)
    (h : ∀ y ∈ X, y ≠ 0 → Multiple q (Q a y-c)) :
    ∀ y ∈ X, Multiple q (Q a y) := by
  obtain ⟨B,rfl⟩ := lattice_frame L
  let i : Fin d := ⟨0,hd⟩
  let z := (n*q) • B i
  have hv : z ∈ X := by
    have hu := hs.shift _ hs.zero _ ((lattice B).smul_of_tower_mem q (gen B i))
    rwa [zero_add,← mul_smul] at hu
  have hne : z ≠ 0 := by
    rw [show z = (n*q) • B i from rfl,← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_ne_zero (by positivity) (B.ne_zero _)
  have hg : z ∈ mult (lattice B) q :=
    mult_dvd _ (dvd_mul_left q n) (mult_of_mem _ (gen B i))
  have hc := ((hf.Q_mult hg).weaken (dvd_pow_self q (by decide : 2 ≠ 0))).sub (h _ hv hne)
  rw [sub_sub_cancel] at hc
  intro y hy
  by_cases h0 : y = 0
  · subst y;simp [Q,multiple_zero]
  have := (h y hy h0).add hc
  rwa [sub_add_cancel] at this

#print axioms DensePhase.insert
#print axioms phase_zero
end Sharpness.Packing.Periodic.Circle
