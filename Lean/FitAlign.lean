import FitLink

/-! Exponential correction of a two-sided approximate match, with one rotation for all depths. -/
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
variable {q ε : ℝ} {f : Space d → Space d}

variable {t : Finset (Space d)}

open Decay

def rot (O : Orth d) (s : Finset (Space d)) := s.image O

theorem mem_rot {O : Orth d} : x ∈ rot O s ↔ ∃ y ∈ s, O y = x := mem_image

theorem rot_dist (O : Orth d) (x : Space d) : dist (O x) 0 = dist x 0 := by
  rw [dist_zero_right,dist_zero_right,O.norm_map]

def Shrinks (P : Params) (d : ℕ) (q A W : ℝ) :=
  ∀ s t : Finset (Space d), ∀ R : ℝ, A ≤ R → 0 ∈ s → 0 ∈ t →
    Good P s 0 R → Good P t 0 R → Match s t 0 R q →
    ∃ O : Orth d, ∀ k : ℕ, Match (rot O s) t 0 (R-A-W*k) (100000002*err q k)

theorem correction (P : Params) (d : ℕ) (hq : Small P q) :
    ∃ A W : ℝ, 0 < A ∧ 0 < W ∧ Shrinks P d q A W := by
  obtain ⟨L,hL,hi⟩ := boost_scale P d (by norm_num : (0:ℝ) < 1/20000000)
  have hr := P.hr
  have hl : 0 < L := by linarith
  have hq' := hq.pos
  have hm := margin_large P
  let A := margin P+1538*L+q
  have hA : 0 < A := by unfold A;linarith
  refine ⟨A,768*L,hA,by positivity,fun s t R hR hs ht gs gt hh => ?_⟩
  obtain ⟨f,a⟩ := choose_mates hq gs gt hh
  have hz : 0 < R := hA.trans_le hR
  have hc := a.center hs ht hz
  have hx : (0:Space d) ∈ window s 0 R := in_window.mpr ⟨hs,by rwa [dist_self]⟩
  obtain ⟨O,hO⟩ := (a.matched hL hi).anchored (by unfold A at hR; linarith) hx
  simp only [hc,sub_zero] at hO
  refine ⟨O,fun k => ?_⟩
  have hk := slab_nonneg hl k
  change Match _ _ _ (R-A-slab L k) _
  constructor
  · intro y hy
    obtain ⟨hy,hd⟩ := in_window.mp hy
    obtain ⟨x,hx',rfl⟩ := mem_rot.mp hy
    rw [rot_dist] at hd
    have hx'' : x ∈ window s 0 R := in_window.mpr ⟨hx',by linarith⟩
    exact ⟨f x,(a.chosen _ hx'').1,hO k x hx'' (by unfold A at hd;linarith)⟩
  · intro y hy
    obtain ⟨hy,hd⟩ := in_window.mp hy
    unfold A at hd
    obtain ⟨x,hx',rfl⟩ := a.onto hy (by linarith)
    have he := (a.chosen _ hx').2
    refine ⟨O x,mem_rot.mpr ⟨x,(in_window.mp hx').1,rfl⟩,?_⟩
    rw [dist_comm]
    exact hO k x hx' (by linarith only [he,hd,dist_triangle x (f x) 0,dist_comm x (f x)])

#print axioms correction
end Sharpness.Packing.Rigid
