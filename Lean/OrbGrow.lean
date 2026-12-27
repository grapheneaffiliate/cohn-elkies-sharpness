import OrbOrth

/-! The infinite matching limit closes exactly when each fixed layer can be used eventually. -/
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

local notation "ω₀" => (Tangent.U : Filter ℕ)
variable {V : ℕ → Orth d}

theorem inverse_along (h : along Y (orient O X) R q) :
    along (orient O.symm Y) X R q := by
  rintro _ ⟨y,hy,rfl⟩ hn
  rw [O.symm.norm_map] at hn
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := h y hy hn
  exact ⟨x,hx,by rwa [← O.dist_map,O.apply_symm_apply]⟩

theorem layers_inclusion (hr : 0 < r) (hs : Separated r Y)
    (ht : ∀ x, Tendsto (fun n => V n x) ω₀ (𝓝 (O x)))
    (h : ∀ (n k : ℕ), along (orient (V n) X) Y (L+n-A-W*k) (err q k)) :
    orient O X ⊆ Y := by
  rintro _ ⟨x,hx,rfl⟩
  by_contra hn
  obtain ⟨a,ha,hf⟩ := away hr hs hn
  have he : Tendsto (err q) atTop (𝓝 0) := by
    unfold err
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)).const_mul q
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds (half_pos ha))).exists
  have hb : ∀ᶠ n : ℕ in ω₀, ‖x‖+A+W*k-L < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.mono_left Tangent.fine).eventually
      (eventually_gt_atTop _)
  obtain ⟨n,hn₁,hn₂⟩ := (hb.and ((ht x).eventually
    (ball_mem_nhds _ (half_pos ha)))).exists
  obtain ⟨y,hy,hd⟩ := h n k _ ⟨x,hx,rfl⟩ (by rw [(V n).norm_map];linarith)
  change dist (V n x) (O x) < a/2 at hn₂
  linarith only [hk,hn₂,hf y hy,hd,dist_triangle y (V n x) (O x),dist_comm y (V n x)]

theorem layer_congruence (hr : 0 < r) (hs : Separated r X) (ht : Separated r Y)
    (h : ∀ n : ℕ, ∃ O : Orth d, Layers (orient O X) Y (L+n) q A W) :
    Congruent X Y := by
  choose V hv using h
  obtain ⟨O,ho⟩ := orth_limit Tangent.U V
  refine ⟨O,Set.Subset.antisymm (layers_inclusion hr ht ho (fun n k => (hv n k).1)) ?_⟩
  have hi := layers_inclusion (V:=fun n => (V n).symm) hr hs (orth_inverse ho)
    (fun n k => inverse_along (hv n k).2)
  exact fun y hy => ⟨O.symm y,hi ⟨_,hy,rfl⟩,O.apply_symm_apply y⟩

def Determines (P : Params) (f : Space d → ℂ) (L q : ℝ) :=
  ∀ X Y : Set (Space d), Witness P f X → Witness P f Y → 0 ∈ X → 0 ∈ Y →
    MatchedAt X Y L q → Congruent X Y

theorem determining_ball (P : Params) (hh : High (𝓕 f)) :
    ∃ L q, 0 < L ∧ Small P q ∧ Determines P f L q := by
  obtain ⟨q,A,W,hc⟩ := control P d
  obtain ⟨L,hL,he⟩ := extends_exists hc hh
  exact ⟨L,q,hc.start.trans_le hL,hc.small, fun _ _ hx hy hx' hy' h =>
    layer_congruence P.hr hx.sep hy.sep (all_layers hc hL he hx hy hx' hy' h)⟩

#print axioms layer_congruence
#print axioms determining_ball
end Sharpness.Packing.Horizon
