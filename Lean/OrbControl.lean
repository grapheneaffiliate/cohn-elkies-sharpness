import OrbSets

/-! A uniform improvement scale for all rooted infinite witnesses. -/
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

theorem to_hits (hx : Contains X s (R+q)) (hy : Contains Y t (R+q))
    (h : along X Y R q) : Hits s t 0 R q := by
  intro x hx'
  obtain ⟨hx',hd⟩ := in_window.mp hx'
  rw [dist_zero_right] at hd
  obtain ⟨y,hy',he⟩ := h x (hx.sub hx') hd
  refine ⟨y,hy.all _ hy' ?_,by rwa [dist_comm]⟩
  linarith only [hd,he,dist_comm x y,dist_triangle y x 0,dist_zero_right y,dist_zero_right x]

theorem of_hits (hx : Contains X s L) (hy : Contains Y t L)
    (h : Hits s t 0 R a) (hr : R ≤ L) (ha : a ≤ b) : along X Y R b := by
  intro x hx' hd
  obtain ⟨y,hy',he⟩ := h x (in_window.mpr
    ⟨hx.all _ hx' (hd.trans_le hr),by rwa [dist_zero_right]⟩)
  exact ⟨y,hy.sub hy',by rw [dist_comm];exact he.trans ha⟩

def Layers (X Y : Set (Space d)) (R q A W : ℝ) :=
  ∀ k : ℕ, Near X Y (R-A-W*k) (err q k)

theorem shift_layers (hq : 0 < q) (k : ℕ) : 100000002*err q (k+27) ≤ err q k := by
  have h := err_pos hq k
  unfold err at *
  rw [pow_add]
  norm_num
  linarith

theorem apply_correction (hq : Small P q) (hA : 0 < A) (hW : 0 < W)
    (hi : Shrinks P d q A W) (hR : A+27*W ≤ R)
    (hx : Witness P f X) (hy : Witness P f Y) (hx' : 0 ∈ X) (hy' : 0 ∈ Y)
    (h : Near X Y R q) :
    ∃ O : Orth d, Layers (orient O X) Y R q (A+27*W) W := by
  have hr : 0 < R := by linarith
  obtain ⟨s,hs,gs⟩ := hx.finite hr hq.pos
  obtain ⟨t,ht,gt⟩ := hy.finite hr hq.pos
  have hp := hq.pos
  obtain ⟨O,ho⟩ := hi s t R (by linarith)
    (hs.all _ hx' (by rw [norm_zero];positivity)) (ht.all _ hy' (by rw [norm_zero];positivity))
    gs gt ⟨to_hits hs ht h.1,to_hits ht hs h.2⟩
  refine ⟨O,fun k => ?_⟩
  have he := ho (k+27)
  rw [Nat.cast_add,Nat.cast_ofNat,show R-A-W*((k:ℝ)+27)=R-(A+27*W)-W*k by ring] at he
  have hv : R-(A+27*W)-W*k ≤ R+q := by
    linarith [mul_nonneg hW.le (Nat.cast_nonneg (α:=ℝ) k)]
  exact ⟨of_hits (hs.orient_set O) ht he.1 hv (shift_layers hp _),
    of_hits ht (hs.orient_set O) he.2 hv (shift_layers hp _)⟩

structure Control (P : Params) (d : ℕ) (q A W : ℝ) : Prop where
  small : Small P q
  start : 0 < A
  step : 0 < W
  improve : ∀ (f : Space d → ℂ) (X Y : Set (Space d)) (R : ℝ), A ≤ R →
    Witness P f X → Witness P f Y → 0 ∈ X → 0 ∈ Y → MatchedAt X Y R q →
      ∃ O : Orth d, Layers (orient O X) Y R q A W

theorem control (P : Params) (d : ℕ) : ∃ q A W, Control P d q A W := by
  obtain ⟨q,hq⟩ := has_small P
  obtain ⟨A,W,hA,hW,hi⟩ := correction P d hq
  refine ⟨q,A+27*W,W,hq,by positivity,hW,?_⟩
  rintro f X Y R hR hx hy hx' hy' ⟨O,h⟩
  obtain ⟨U,hu⟩ := apply_correction hq hA hW hi hR (hx.oriented O) hy (orient_zero O hx') hy' h
  exact ⟨O.trans U,by rwa [orient_trans] at hu⟩

#print axioms control
end Sharpness.Packing.Horizon
