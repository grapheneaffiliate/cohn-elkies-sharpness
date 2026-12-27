import FitRoot

/-! A single motion, valid simultaneously at all integer depths. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

open RigidPair
variable {q ε a : ℝ} {f : Space d → Space d}

namespace Decay
variable {n k : ℕ} {T U : Motion d}

theorem slab_floor (hl : 0 < L) (ha : 0 ≤ a) :
    ∃ n : ℕ, slab L n ≤ a ∧ a < slab L n + 768*L := by
  let n := ⌊a/(768*L)⌋₊
  have he : (n:ℝ) ≤ a/(768*L) := Nat.floor_le (by positivity)
  have he' : a/(768*L) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  unfold slab
  exact ⟨n,by linarith only [(le_div_iff₀ (by positivity)).mp he],
    by linarith only [(div_lt_iff₀ (by positivity)).mp he']⟩

theorem slab_mono (hl : 0 < L) : StrictMono (slab L) :=
  fun _ _ h => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) (by positivity)

namespace Matched
variable (h : Matched P s f c R L q)
include h

theorem one (hR : 770*L ≤ R) :
    ∃ T : Motion d, ∀ k : ℕ, ∀ z ∈ s, dist z c + slab L k + 1538*L ≤ R →
      dist (f z) (T z) ≤ 50000001*err q k := by
  have hl := h.pos
  obtain ⟨N,hN,hN'⟩ := slab_floor hl (sub_nonneg.mpr hR)
  obtain ⟨T,hT⟩ := h.local_fit (p:=c) (k:=N) (by rw [dist_self];linarith)
  refine ⟨T,fun k z hz hd => ?_⟩
  have hzk : dist z c + slab L k ≤ slab L N := by linarith
  have hk : k ≤ N := (slab_mono hl).le_iff_le.mp (by linarith [dist_nonneg (x:=z) (y:=c)])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨U,hU⟩ := h.local_fit (p:=z) (k:=k) (by linarith)
  rw [slab_add] at hzk
  have he := h.root (by linarith) hT (by linarith) hU (B:=0) le_rfl
    (z:=z) (by rw [dist_self,zero_mul])
  have hu := hU z (in_window.mpr ⟨hz,by rw [dist_self];positivity⟩)
  unfold factor at he
  linarith only [he,hu,dist_triangle (f z) (U z) (T z),dist_comm (U z) (T z)]

theorem anchored (hR : 770*L ≤ R) (hc : c ∈ s) :
    ∃ O : Orth d, ∀ k : ℕ, ∀ z ∈ s, dist z c + slab L k + 1538*L ≤ R →
      dist (f z-f c) (O (z-c)) ≤ 100000002*err q k := by
  obtain ⟨T,hT⟩ := h.one hR
  refine ⟨T.O,fun k z hz hd => ?_⟩
  have he : T.O (z-c) = T z-T c := by
    rw [map_sub]
    exact (add_sub_add_right_eq_sub _ _ T.b).symm
  have ha := hT k z hz hd
  have hb := hT k c hc (by rw [dist_self];linarith [dist_nonneg (x:=z) (y:=c)])
  rw [he]
  exact (dist_sub_sub_le _ _ _ _).trans (by linarith only [ha,hb])

#print axioms anchored
end Matched
end Decay
end Sharpness.Packing.Rigid
