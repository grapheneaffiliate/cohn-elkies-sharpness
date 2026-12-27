import CirCutoff

/-! Eventual representation on every nonzero entry of the finite cyclic sequence. -/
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

def Hit (X : Set (Space d)) (a r : ℝ) := ∃ y ∈ X, Q a y = r

theorem Progression.hits (h : Progression X a m v) :
    ∀ᶠ r : ℝ in atTop, Multiple m (r-v) → Hit X a r := by
  obtain ⟨c,hc,hh⟩ := h
  filter_upwards [hh,eventually_gt_atTop 0] with r hh hr hv
  exact (hh hv).point hc hr

theorem finite_hits {F : ℤ → Prop} {T : ℕ} [NeZero m]
    (h : ∀ j : ℤ, F j → Progression X a m (c+(T:ℝ)*j))
    (hf : ∀ i j : ℤ, (i:ZMod m) = j → F i → F j) :
    ∀ᶠ r : ℝ in atTop, ∀ j : ℤ, F j → r = c+(T:ℝ)*j → Hit X a r := by
  have hh : ∀ i : ZMod m, ∀ᶠ r : ℝ in atTop,
      F i.val → Multiple m (r-(c+(T:ℝ)*i.val)) → Hit X a r := by
    intro i
    by_cases hi : F i.val
    · filter_upwards [(h _ hi).hits] with r hr _
      rw [Int.cast_natCast] at hr
      exact hr
    exact Eventually.of_forall fun _ hi' => (hi hi').elim
  filter_upwards [eventually_all.mpr hh] with r hr j hj he
  let i := (j:ZMod m)
  have hi : (j:ZMod m) = ((i.val:ℤ):ZMod m) := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hd : (m:ℤ) ∣ j-i.val := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hi.symm
  have hv := (multiple_int.mpr hd).mul T
  rw [Int.cast_natCast,Int.cast_sub,Int.cast_natCast] at hv
  apply hr i (hf _ _ hi hj)
  rw [he,add_sub_add_left_eq_sub,← mul_sub]
  exact hv

theorem Cutoff.mesh [DiscreteTopology L] [IsZLattice ℝ L] [NeZero n]
    (hc : Cutoff d m) (hf : Form L a) (hb : Form (dual L) b)
    (he : a*b = N) (hN : N ∣ n) (hm : m ∣ n)
    (hs : Support L n X) (hl : LocalMesh L a n T E X) :
    ∃ (c : ℤ) (F : ZMod n → ℝ), F 0 ≠ 0 ∧ Cyclic.GapResult F E ∧
      ∀ᶠ r : ℝ in atTop, ∀ j : ℤ, F j ≠ 0 → r = c+(T:ℝ)*j → Hit X a r := by
  obtain ⟨_,hT,_,_,c,F,h0,hg,h⟩ := hl
  refine ⟨c,F,h0,hg,finite_hits (m:=n^6) (F:=fun j : ℤ => F j ≠ 0)
    (fun j hj => hc hf hb he hN hm (NeZero.pos n) hT hs (h j hj)) ?_⟩
  intro i j hij hi
  have h' : (i:ZMod n) = j := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hij ⊢
    rw [Nat.cast_pow] at hij
    exact (dvd_pow_self _ (by decide : 6 ≠ 0)).trans hij
  rwa [← h']

#print axioms Progression.hits
#print axioms finite_hits
#print axioms Cutoff.mesh
end Sharpness.Packing.Periodic.Circle
