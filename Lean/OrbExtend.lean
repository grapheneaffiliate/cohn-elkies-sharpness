import OrbFail

/-! A uniform extension radius for arbitrary rooted witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

def Extends (P : Params) (f : Space d → ℂ) (L q A W : ℝ) :=
  ∀ R : ℝ, L ≤ R → ∀ (X Y : Set (Space d)), Witness P f X → Witness P f Y →
    Layers X Y R q A W → along X Y (R+1) q

theorem extends_exists (hc : Control P d q A W) (hh : High (𝓕 f)) :
    ∃ L, A ≤ L ∧ Extends P f L q A W := by
  by_contra! h
  have hn : ∀ n : ℕ, ∃ (R : ℝ) (X Y : Set (Space d)) (x : Space d),
      (n:ℝ) ≤ R ∧ Miss P f X Y x R q A W := by
    intro n
    have he := h (max A n) (le_max_left _ _)
    unfold Extends along at he
    push Not at he
    obtain ⟨R,hR,X,Y,hx,hy,hl,x,hm,hr,hf⟩ := he
    exact ⟨R,X,Y,x,le_trans (le_max_right _ _) hR,hx,hy,hl,hm,hr,hf⟩
  choose ρ u v x hρ he using hn
  exact no_misses (F:=Tangent.U) hc hh he
    ((tendsto_atTop_mono hρ tendsto_natCast_atTop_atTop).mono_left Tangent.fine)

theorem all_layers (hc : Control P d q A W) (hL : A ≤ L) (he : Extends P f L q A W)
    (hx : Witness P f X) (hy : Witness P f Y) (hx' : 0 ∈ X) (hy' : 0 ∈ Y)
    (h : MatchedAt X Y L q) (n : ℕ) : ∃ O : Orth d, Layers (orient O X) Y (L+n) q A W := by
  have hln (m : ℕ) : L ≤ L + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  apply hc.improve f _ _ _ (hL.trans (hln n)) hx hy hx' hy'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨O,hO⟩ := hc.improve f _ _ _ (hL.trans (hln n)) hx hy hx' hy' ih
    rw [Nat.cast_succ,← add_assoc]
    exact ⟨O,he _ (hln n) _ _ (hx.oriented O) hy hO,he _ (hln n) _ _ hy (hx.oriented O) hO.symm⟩

#print axioms extends_exists
#print axioms all_layers
end Sharpness.Packing.Horizon
