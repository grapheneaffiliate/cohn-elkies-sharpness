import FitMotion

/-! Improvement for arbitrary matched balls with a uniform scale and a relative error. -/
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

namespace Motion
variable {T : Motion d}

def correct (T : Motion d) (p : Space d) (q : ℝ) (O : Orth d) (b : Space d) :
    Motion d :=
  ⟨O.trans T.O,T.O (p-O p+q • b) + T.b⟩

theorem correct_dist (hq : 0 < q) (O : Orth d) (b : Space d) :
    dist (f x) (T.correct p q O b x) =
      ‖(x-p)+q • T.displ f q x - (O (x-p)+q • b)‖ := by
  rw [displ,smul_inv_smul₀ hq.ne',← T.O.norm_map (_-_),dist_eq_norm]
  simp only [map_sub,map_add,T.O.apply_symm_apply]
  change ‖f x - (T.O (O x) + (T.O (p-O p+q • b) + T.b))‖ = _
  rw [map_add,map_sub]
  congr 1
  abel

theorem boost (h : Link P s f p (6*R)) (hr : 4*P.r ≤ R)
    (hu : ∀ Y : State d P, ∀ t, Exact Y t → Y.R = R → Improved Y t ε)
    (hq : 0 < q) (hq' : q ≤ 2) (hf : Fits s f p (6*R) T q) :
    ∃ U : Motion d, Fits s f p (R/32) U (q*ε) := by
  let Y : State d P :=
    ⟨s,p,R,hr,T.displ f q,h.good,T.disp_harmonic h q,fun x hx => T.disp_bound hq (hf x hx)⟩
  have he : Exact Y (q/2) := ⟨by positivity,by linarith,
    fun x hx y hy hxy => T.disp_exact h hq hx hy hxy⟩
  obtain ⟨O,b,hb⟩ := hu Y _ he rfl
  refine ⟨T.correct p q O b,fun x hx => ?_⟩
  have hc := hb x hx
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  rw [correct_dist hq]
  exact hc
end Motion

def Boost (P : Params) (d : ℕ) (L ε : ℝ) : Prop :=
  ∀ (s : Finset (Space d)) f p, Link P s f p (768*L) →
    ∀ (T : Motion d) q, 0 < q → q ≤ 2 → Fits s f p (768*L) T q →
      ∃ U : Motion d, Fits s f p (4*L) U (q*ε)

theorem boost_scale (P : Params) (d : ℕ) (he : 0 < ε) :
    ∃ L : ℝ, 8*P.r ≤ L ∧ Boost P d L ε := by
  obtain ⟨M,hM,h⟩ := improvement P d he
  have hr := P.hr
  let L := M+8*P.r
  have hL : 8*P.r ≤ L := by unfold L; linarith
  have hm : M ≤ L := by unfold L; linarith
  refine ⟨L,hL,fun s f p hs T q hq hq' hf => ?_⟩
  rw [show 768*L=6*(128*L) by ring] at hs hf
  rw [show 4*L=128*L/32 by ring]
  exact Motion.boost hs (by linarith) (fun Y t hy hR => h Y t hy (by linarith))
    hq hq' hf

#print axioms boost_scale
end Sharpness.Packing.Rigid
