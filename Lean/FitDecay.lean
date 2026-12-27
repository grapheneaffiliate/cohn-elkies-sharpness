import FitGlue

/-! Halving the error on every successive interior layer. -/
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

def err (q : ℝ) (k : ℕ) : ℝ := q*(1/2)^k

theorem err_zero (q : ℝ) : err q 0 = q := by simp [err]

theorem err_succ (q : ℝ) (k : ℕ) : err q (k+1) = err q k/2 := by
  rw [err,pow_succ,err]
  ring

theorem err_pos (hq : 0 < q) (k : ℕ) : 0 < err q k := by unfold err; positivity

theorem err_anti (hq : 0 < q) : Antitone (err q) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [err_succ]
  linarith [err_pos hq k]

def slab (L : ℝ) (k : ℕ) := 768*L*(k:ℝ)

theorem slab_succ (L : ℝ) (k : ℕ) : slab L (k+1) = slab L k + 768*L := by
  simp [slab,mul_add]

theorem slab_zero (L : ℝ) : slab L 0 = 0 := by simp [slab]

theorem slab_nonneg (hl : 0 < L) (k : ℕ) : 0 ≤ slab L k := by unfold slab; positivity

structure Matched (P : Params) (s : Finset (Space d)) (f : Space d → Space d)
    (c : Space d) (R L q : ℝ) : Prop where
  size : 8*P.r ≤ L
  improve : Boost P d L (1/20000000)
  link : Link P s f c R
  hq : 0 < q
  small : q ≤ 1/10000000
  near : ∀ x ∈ s, dist (f x) x ≤ q

namespace Matched
variable (h : Matched P s f c R L q)
include h

theorem pos : 0 < L := by linarith [P.hr,h.size]

theorem local_fit (hp : dist p c + slab L k + 2*L ≤ R) :
    ∃ T : Motion d, Fits s f p (4*L) T (err q k) := by
  have hl := h.pos
  induction k generalizing p with
  | zero =>
    rw [err_zero]
    refine ⟨⟨LinearIsometryEquiv.refl ℝ _,0⟩,fun x hx => ?_⟩
    change dist (f x) (x+0) ≤ q
    rw [add_zero]
    exact h.near x (in_window.mp hx).1
  | succ k ih =>
    rw [slab_succ] at hp
    have he := err_pos h.hq k
    have hb := slab_nonneg hl k
    have hloc : LocalFits s f p (768*L) L (err q k) :=
      fun x hx => ih (by linarith only [hx,hp,dist_triangle x p c])
    obtain ⟨T,ht⟩ := hloc p (by rw [dist_self];positivity)
    have h₁ := glue h.size (h.link.good.mono (by linarith)) hloc he.le ht
    have h₂ := (err_anti h.hq (Nat.zero_le k)).trans_eq (err_zero q)
    obtain ⟨U,hu⟩ := h.improve _ _ _ (h.link.mono (by linarith)) T _
      (by positivity) (by linarith only [h₂,h.small]) h₁
    rw [err_succ,show err q k / 2 = (10000000*err q k)*(1/20000000) by ring]
    exact ⟨U,hu⟩

theorem surrounding (hp : dist p c + slab L k + 770*L ≤ R) :
    LocalFits s f p (768*L) L (err q k) ∧ Good P s p (770*L) :=
  ⟨fun x hx => h.local_fit (by linarith only [hx,hp,dist_triangle x p c]),
    h.link.good.mono (by linarith only [hp,slab_nonneg h.pos k])⟩

end Matched
#print axioms Matched.local_fit
end Decay
end Sharpness.Packing.Rigid
