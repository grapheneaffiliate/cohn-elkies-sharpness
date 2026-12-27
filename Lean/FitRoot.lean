import FitDecay

/-! Control one fixed root motion through all layers, including off-center evaluations. -/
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

theorem weaken {q' : ℝ} (hT : Fits s f p R T q) (h : q ≤ q') : Fits s f p R T q' :=
  fun x hx => (hT x hx).trans h

theorem slab_add (L : ℝ) (n k : ℕ) : slab L (n+k) = slab L n + slab L k := by
  simp [slab,mul_add]

def factor (B : ℝ) := 50000000+20000*B

theorem budget (hb : 0 ≤ B) (ht : 0 ≤ a) :
    factor (B+768)*(a/2) + ((768:ℕ)+1:ℝ)*((10+8*(B+768+768))*a) ≤ factor B*a := by
  unfold factor
  norm_num
  linarith only [ht,mul_nonneg hb ht]

theorem start_budget (hb : 0 ≤ B) (ht : 0 ≤ a) :
    ((768:ℕ)+1:ℝ)*((10+8*(B+768))*a) ≤ factor B*a := by
  unfold factor
  norm_num
  linarith only [ht,mul_nonneg hb ht]

namespace Matched

theorem root (h : Matched P s f c R L q)
    (hN : slab L (n+k)+770*L ≤ R) (hT : Fits s f c (4*L) T (err q (n+k)))
    (hp : dist p c ≤ slab L n) (hU : Fits s f p (4*L) U (err q k))
    (hB : 0 ≤ B) (hz : dist z p ≤ B*L) :
    dist (T z) (U z) ≤ factor B * err q k := by
  have hl := h.pos
  induction n generalizing k p U B with
  | zero =>
    rw [slab_zero,dist_le_zero] at hp
    subst p
    rw [zero_add] at hN hT
    obtain ⟨hf,g⟩ := h.surrounding (p:=c) (k:=k) (by rw [dist_self];linarith)
    have he := chain_moves h.size g hf hT hU hz (n:=768) (by norm_num)
      (by rw [dist_self];positivity)
    exact he.trans (start_budget hB (err_pos h.hq k).le)
  | succ n ih =>
    rw [slab_succ] at hp
    rw [show n.succ+k=n+(k+1) by omega] at hN hT
    obtain ⟨m,h₁,h₂⟩ := midpoint_step (by positivity) hp (slab_nonneg hl n)
    have h₃ := hN
    rw [slab_add,slab_succ] at h₃
    have h₄ : dist z m ≤ (B+768)*L := by linarith only [hz,dist_triangle z p m,h₁]
    obtain ⟨V,hv⟩ := h.local_fit (p:=m) (k:=k+1) (by rw [slab_succ];linarith)
    have hi := ih hN hT h₂ hv (by positivity) h₄
    obtain ⟨hf,g⟩ := h.surrounding (p:=m) (k:=k) (by linarith)
    have hv' := weaken hv (err_anti h.hq (Nat.le_succ k))
    have he := chain_moves h.size g hf hv' hU h₄ (n:=768) (by norm_num) (by simpa using h₁)
    rw [err_succ] at hi
    exact (dist_triangle (T z) (V z) (U z)).trans
      ((add_le_add hi he).trans (budget hB (err_pos h.hq k).le))

#print axioms root
end Matched
end Decay
end Sharpness.Packing.Rigid
