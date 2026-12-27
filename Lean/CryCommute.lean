import CryContraction

/-! Descent of the commutator through discrete symmetries. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

theorem small_err (K : ℝ) (hr : 0 < r) : ∃ n : ℕ, err (1/16) n * K < r := by
  have he : Tendsto (fun n => err (1/16) n * K) atTop (𝓝 0) := by
    unfold err
    simpa only [mul_zero,zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)).const_mul (1/16)).mul_const K
  exact (he.eventually (gt_mem_nhds hr)).exists

theorem tilt_commute (h : Witness P f X) (h₀ : 0 ∈ X)
    (hs : Preserves X S) (ht : Preserves X T)
    (hs' : Tilt S.O (1/16)) (ht' : Tilt T.O (1/16)) :
    Function.Commute ⇑S.O ⇑T.O := by
  by_contra hn
  let K := 16*(‖S.b‖+‖T.b‖)
  have hK : 0 ≤ K := by unfold K;positivity
  have hS : Size S K (1/16) := ⟨hs',by unfold K;linarith [norm_nonneg T.b]⟩
  have hq : 0 < (1:ℝ)/16 := by norm_num
  have hle (n : ℕ) : err (1/16) n ≤ 1/16 :=
    (err_anti hq (Nat.zero_le n)).trans_eq (err_zero _)
  have hall (n : ℕ) : ∃ G : Motion d, Preserves X G ∧ Size G K (err (1/16) n) ∧
      ¬Function.Commute ⇑S.O ⇑G.O := by
    induction n with
    | zero =>
      rw [err_zero]
      exact ⟨T,ht,⟨ht',by unfold K;linarith [norm_nonneg S.b]⟩,hn⟩
    | succ n ih =>
      obtain ⟨G,hg,hg',hn'⟩ := ih
      rw [err_succ]
      refine ⟨bracket S G,hs.bracket hg,hS.step hg' hK (err_pos hq _).le (hle _),fun hc => hn' ?_⟩
      have hz := central_trivial (bracket_rot S G) hc
        (fun x => (hg'.tilt x).trans (mul_le_mul_of_nonneg_right (hle n) (norm_nonneg _)))
      exact fun x => (bracket_rot S G x).symm.trans (hz _)
  obtain ⟨n,hn'⟩ := small_err K P.hr
  obtain ⟨G,hg,hg',hne⟩ := hall n
  have hz := discrete h h₀ hg
    (fun x => (hg'.tilt x).trans (mul_le_mul_of_nonneg_right (hle n) (norm_nonneg _)))
    (hg'.shift.trans_lt hn')
  exact hne (fun x => by rw [hz x,hz (S.O x)])

theorem bracket_pure (h : Witness P f X) (h₀ : 0 ∈ X)
    (hs : Preserves X S) (ht : Preserves X T)
    (hs' : Tilt S.O (1/16)) (ht' : Tilt T.O (1/16)) : Trivial (bracket S T).O := by
  intro x
  obtain ⟨y,rfl⟩ := T.O.surjective x
  obtain ⟨z,rfl⟩ := S.O.surjective y
  exact (bracket_rot S T z).trans (tilt_commute h h₀ hs ht hs' ht' z)

#print axioms tilt_commute
#print axioms bracket_pure
end Sharpness.Packing.Horizon.Crystal
