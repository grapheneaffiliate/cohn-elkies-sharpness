import CirSpheres

/-! Quantitative representation on a fixed progression in a periodic support. -/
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

def Plentiful (X : Set (Space d)) (a r c : ℝ) : Prop :=
  ∃ s : Finset (Space d), (∀ y ∈ s, y ∈ X ∧ Q a y = r) ∧ c * countWeight d r ≤ s.card

def Progression (X : Set (Space d)) (a : ℝ) (k : ℕ) (v : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop, Multiple k (r-v) → Plentiful X a r c

theorem Plentiful.weaken (h : Plentiful X a r c) (h' : b ≤ c) :
    Plentiful X a r b := by
  obtain ⟨s,hs,ht⟩ := h
  exact ⟨s,hs,(mul_le_mul_of_nonneg_right h' (countWeight_nn _ _)).trans ht⟩

theorem Plentiful.point (h : Plentiful X a r c) (hc : 0 < c) (hr : 0 < r) :
    ∃ y ∈ X, Q a y = r := by
  obtain ⟨s,hs,ht⟩ := h
  have hn : 0 < (s.card:ℝ) := (mul_pos hc (countWeight_pos d hr)).trans_le ht
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < s.card by exact_mod_cast hn)
  exact ⟨y,hs _ hy⟩

theorem inject_shift (hm : 0 < m) (x : Space d) :
    Function.Injective (fun y : Space d => x + m • y) := by
  intro y z he
  have hv : m • y = m • z := add_left_cancel he
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ] at hv
  exact smul_right_injective _ (by positivity : (m:ℝ) ≠ 0) hv

theorem Local.progression_aux (hs : Support L n X) (hx : x ∈ X)
    (hG : 0 < G) (hn : 0 < n) (he : G*U = n^3) (hv : Multiple (n^3*G) (Q a x-v))
    (hh : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop, (∃ i : ℤ, r-Q (a*U) (part (n^3) x) = i) →
      ∃ s : Finset (Space d), (∀ y ∈ s, y ∈ L ∧ Q (a*U) (part (n^3) x+y) = r) ∧
        c * countWeight d r ≤ s.card) :
    Progression X a (n^6) v := by
  obtain ⟨c,hc,h⟩ := hh
  let m := n^3
  have hm : 0 < m := by unfold m;positivity
  have hd : m*G ∣ n^6 := by
    rw [show 6 = 3+3 from rfl,pow_add]
    exact Nat.mul_dvd_mul (dvd_refl m) (dvd_of_mul_right_eq _ he)
  let z := (m:ℝ)*G
  have hz : 0 < z := by unfold z;positivity
  refine ⟨c/countWeight d z,div_pos hc (countWeight_pos d hz),?_⟩
  filter_upwards [eventually_gt_atTop 0,(tendsto_id.atTop_div_const hz).eventually h] with r hr h'
  intro hrv
  obtain ⟨i,hi⟩ := (hrv.weaken hd).sub hv
  rw [sub_sub_sub_cancel_right,Nat.cast_mul] at hi
  have hQ := translated_Q hm he a x 0
  rw [smul_zero,add_zero,add_zero] at hQ
  have hi' : r/z-Q (a*U) (part m x) = i := by
    rw [sub_eq_iff_eq_add,div_eq_iff hz.ne']
    change Q a x = z * Q (a*U) (part m x) at hQ
    change r - Q a x = z * i at hi
    linarith
  obtain ⟨s,hs',ht⟩ := h' ⟨i,hi'⟩
  refine ⟨s.map ⟨_,inject_shift hm x⟩,?_,?_⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    obtain ⟨hw',hw''⟩ := hs' _ hw
    change x+m • w ∈ X ∧ Q a (x+m • w) = r
    have hmw : m • w ∈ mult L n := by
      rw [show m = n*n^2 by dsimp [m];ring,mul_smul]
      exact mult_of_mem _ (L.toAddSubgroup.nsmul_mem hw' _)
    refine ⟨hs.shift_mult hx hmw,?_⟩
    rw [translated_Q hm he,hw'']
    exact mul_div_cancel₀ _ hz.ne'
  rw [card_map,div_mul_eq_mul_div]
  change c * countWeight d (r/z) ≤ _ at ht
  rwa [countWeight_div d hr.le,← mul_div_assoc] at ht

#print axioms Plentiful.point
#print axioms Local.progression_aux
end Sharpness.Packing.Periodic.Circle
