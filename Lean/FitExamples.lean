import CryRegular
import CryLattice
import OrbTypes
import HolUnique
import HorWitness
import HorPatch
import FitPairs
import GeoEvidence

/-! Arbitrarily large concrete instances of the hypotheses in both sharp dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

theorem example_fields (hd : d = 8 ∨ d = 24) :
    ∃ P : Params, P.r = unitRadius d ∧
      ∀ R : ℝ, 4*P.r ≤ R → ∃ X : State d P, X.R = R ∧ X.p = 0 ∧
      (∀ x, X.w x = (6*R)⁻¹ • x) ∧
      ∃ x ∈ window X.s 0 R, X.w x ≠ 0 := by
  obtain ⟨S,f,δ,_,_,hg⟩ := regular_examples hd
  obtain ⟨P,L,hr,_,hL,hh⟩ := from_regular (unitRadius_pos d) hg
  refine ⟨P,hr,?_⟩
  intro R hR
  have h₁ := P.hr
  have h₀ : 0 < R := by linarith
  obtain ⟨s,h⟩ := hg.family (6*R+L) (1/2) (by positivity) (by norm_num) (by norm_num)
  have g := hh _ _ _ h
  rw [add_sub_cancel_right] at g
  let w := fun x : Space d => (6*R)⁻¹ • x
  have hw : Harmonic P.r s w 0 (6*R) := by
    intro x hx
    have hb : ∑ y ∈ contacts P.r s x, (x-y) = 0 := g.balance x hx
    simp only [HarmonicAt,w,← smul_sub,← smul_sum,hb,smul_zero]
  have hu : ∀ x ∈ window s 0 (6*R), ‖w x‖ ≤ 1 := by
    intro x hx
    have he := (in_window.mp hx).2
    rw [dist_zero_right] at he
    rw [show w x = (6*R)⁻¹ • x by rfl,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos (by positivity : 0 < 6*R),inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr he.le
  refine ⟨⟨s,0,R,hR,w,g,hw,hu⟩,rfl,rfl,fun _ => rfl,?_⟩
  let v : Space d := (2*P.r) • basis d ⟨0,by omega⟩
  have hv : ‖v‖ = 2*P.r := by
    unfold v
    rw [norm_smul,basis_unit,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  obtain ⟨x,hx,hxv⟩ := g.cover v (by rw [mem_ball,dist_zero_right,hv];linarith)
  have hn : x ≠ 0 := by
    rintro rfl
    rw [dist_zero_right,hv] at hxv
    linarith
  have hi : dist x 0 < R := by
    linarith only [hxv,hv,dist_triangle x v 0,dist_comm v x,dist_zero_right v,hR,h₁]
  exact ⟨x,in_window.mpr ⟨hx,hi⟩,smul_ne_zero (by positivity : (6*R)⁻¹ ≠ 0) hn⟩

open RigidPair in
theorem exact_examples (hd : d = 8 ∨ d = 24) :
    ∃ P : Params, P.r = unitRadius d ∧
      ∀ R : ℝ, 4*P.r ≤ R → ∃ X : State d P, X.R = R ∧
      (∀ x, ‖X.w x‖ = 1) ∧ Exact X (1/2) ∧
      ∃ x ∈ X.s, ∃ y ∈ X.s, dist x y = P.r := by
  obtain ⟨P,hP,hh⟩ := example_fields hd
  refine ⟨P,hP,?_⟩
  intro R hR
  obtain ⟨Y,rfl,hp,_,x,hx,_⟩ := hh R hR
  let e := basis d ⟨0,by omega⟩
  have h : ‖e‖ = 1 := basis_unit _
  have hy : x ∈ window Y.s Y.p (6*Y.R) := by
    rw [hp]
    exact window_mono (by rw [dist_self]; linarith [Y.pos]) hx
  obtain ⟨y,hy',hxy,_⟩ := Y.good.inward x hy e h
  let Z : State d P := { Y with
    w := fun _ => e
    harmonic := fun _ _ => by simp [HarmonicAt]
    bound := fun _ _ => h.le }
  refine ⟨Z,rfl,fun _ => h,⟨by norm_num,by norm_num,?_⟩,x,(in_window.mp hx).1,y,hy',hxy⟩
  intro u hu v hv huv
  simp [Z]

#print axioms exact_examples
#print axioms example_fields
end Sharpness.Packing.Rigid

namespace Sharpness.Packing.Horizon
open Rigid RigidPair Decay Strain
variable {d : ℕ}

theorem matching_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Params) (q A W : ℝ), P.r = unitRadius d ∧ Small P q ∧ 0 < A ∧ 0 < W ∧
      Shrinks P d q A W ∧
      ∀ R : ℝ, A ≤ R → ∃ s : Finset (Space d), 0 ∈ s ∧ Good P s 0 R ∧
        Match s s 0 R q ∧ (∃ x ∈ s, ‖x‖ = P.r) ∧
        ∃ O : Orth d, ∀ k : ℕ, Match (rot O s) s 0 (R-A-W*k) (100000002*err q k) := by
  obtain ⟨_,f,δ,_,_,hg⟩ := regular_examples hd
  have hr := unitRadius_pos d
  obtain ⟨P,L,hP,_,hL,hh⟩ := from_regular hr hg
  obtain ⟨q,hq⟩ := has_small P
  obtain ⟨A,W,hA,hW,h⟩ := correction P d hq
  refine ⟨P,q,A,W,hP,hq,hA,hW,h,?_⟩
  intro R hR
  have hp := hA.trans_le hR
  let T := R+L+2*unitRadius d
  obtain ⟨u,hu⟩ := hg.family T (1/2) (by unfold T; positivity) (by norm_num) (by norm_num)
  obtain ⟨c,hc,hdc⟩ := hu.cover 0 (mem_ball_self (by unfold T;linarith))
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let X := move O c (u:Set (Space d))
  have hX : Solid (unitRadius d) f X (ball 0 (R+L-unitRadius d)) :=
    Solid.move_ball hg.opt.radial ((solid_patch hg.opt hu).mono (window_ball
      (by rw [dist_comm];unfold T;linarith))) O
  let s := view X 0 (R+L)
  have hc' : (0:Space d) ∈ s :=
    (mem_view hr hX.sep).mpr ⟨move_root O hc,by rw [dist_self];positivity⟩
  have g : Good P s 0 R := by
    have g' := hh _ _ _ (hX.patch hr hg.opt (by positivity))
    rwa [add_sub_cancel_right] at g'
  have ht : Hits s s 0 R q :=
    fun x hx => ⟨x,(in_window.mp hx).1,by rw [dist_self];exact hq.pos.le⟩
  have h₀ : (0:Space d) ∈ window s 0 R := in_window.mpr ⟨hc',by rwa [dist_self]⟩
  obtain ⟨x,hx,he,_⟩ := g.inward 0 h₀ (basis d ⟨0,by omega⟩) (basis_unit _)
  rw [dist_zero_left] at he
  exact ⟨s,hc',g,⟨ht,ht⟩,⟨x,hx,he⟩,h s s R hR hc' hc' g g ⟨ht,ht⟩⟩

#print axioms matching_examples
end Sharpness.Packing.Horizon

namespace Sharpness.Packing.Horizon
open Rigid

theorem spectral_examples {d : ℕ} (hd : d = 8 ∨ d = 24) :
    ∃ P : Params, P.r = unitRadius d ∧
      ∃ (f : Space d → ℂ) (X : Set (Space d)), 0 ∈ X ∧ Witness P f X := by
  obtain ⟨_,P,hP,f,_,h⟩ := witness_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  exact ⟨P,hP,f,h.rooted⟩

#print axioms spectral_examples
end Sharpness.Packing.Horizon

namespace Sharpness.Packing.Horizon.Boundary
open scoped FourierTransform
open Rigid
variable {d : ℕ}

theorem halfspace_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)) (e : Space d) (q : ℝ),
      P.r = unitRadius d ∧ 0 ∈ X ∧ Witness P f X ∧ ‖e‖ = 1 ∧ Small P q ∧
      Tail e X X 0 1 q ∧
      (∀ k : ℕ, ∃ x ∈ X, ⟪e,x⟫ < -(k:ℝ)) ∧
      ∀ Y : Set (Space d), Separated P.r Y → Spectral (𝓕 f) Y →
        Tail e X Y 0 1 q → Tail e Y X 0 1 q → X = Y := by
  obtain ⟨P,hP,f,X,hx,h⟩ := spectral_examples hd
  obtain ⟨q,hq⟩ := has_small P
  let e := basis d ⟨0,by omega⟩
  have he : ‖e‖ = 1 := basis_unit _
  refine ⟨P,f,X,e,q,hP,hx,h,he,hq,?_,?_,fun _ ht hy h₁ h₂ =>
    halfspace P.hr h.sep ht he le_rfl one_pos hq.pos (by linarith [hq.tiny])
      hq.sep h₁ h₂ h.high h.tests hy⟩
  · intro k x h' _
    exact ⟨x,h',by rw [dist_self];exact (Decay.err_pos hq.pos _).le⟩
  intro k
  let p := (-(k:ℝ)-P.r) • e
  obtain ⟨x,hx',hd'⟩ := h.cover p
  have hv : ⟪e,p⟫ = -(k:ℝ)-P.r := by
    unfold p
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  exact ⟨x,hx',by linarith only [hv,hd',(abs_le.mp (height_change he p x)).2]⟩

#print axioms halfspace_examples
end Sharpness.Packing.Horizon.Boundary

namespace Sharpness.Packing.Horizon
open Rigid
variable {d : ℕ}

theorem few_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)),
      P.r = unitRadius d ∧ 0 ∈ X ∧ Witness P f X ∧ FewRoots X ∧
      ∀ B : ℝ, 0 < B → ∃ x ∈ X, ∃ y ∈ X, B < dist x y ∧
        Congruent (recenter X x) (recenter X y) := by
  obtain ⟨P,hP,f,X,hx,h⟩ := spectral_examples hd
  refine ⟨P,f,X,hP,hx,h,h.few,fun B hb => ?_⟩
  obtain ⟨D,hd',hg⟩ := h.few
  let e := basis d ⟨0,by omega⟩
  have he : ‖e‖ = 1 := basis_unit _
  let v := (B+D+P.r) • e
  have hr := P.hr
  have hn : ‖v‖ = B+D+P.r := by
    rw [show v = (B+D+P.r) • e by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      he,mul_one]
  obtain ⟨x,hx',ha⟩ := h.cover v
  obtain ⟨y,hy,hy',hh⟩ := hg _ hx'
  refine ⟨x,hx',y,hy,?_,hh⟩
  linarith only [dist_triangle v x y,dist_triangle v y 0,dist_zero_right v,dist_zero_right y,
    hy',ha,hn]

#print axioms few_examples
end Sharpness.Packing.Horizon

namespace Sharpness.Packing.Horizon.Crystal
open Rigid
variable {d : ℕ}

theorem period_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)),
      P.r = unitRadius d ∧ 0 ∈ X ∧ Witness P f X ∧
      ∃ (_ : DiscreteTopology (periods X)) (_ : IsZLattice ℝ (periods X)) (s : Finset (Space d)),
        MotifCover s X ∧ ∀ B : ℝ, 0 < B → ∃ v ∈ periods X, B < ‖v‖ := by
  obtain ⟨_,P,f,X,hp,hx,h,dt,hL,s,hs⟩ := periodic_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  refine ⟨P,f,X,hp,hx,h,dt,hL,s,hs,fun B hb => ?_⟩
  obtain ⟨K,hk,hh⟩ := period_cover h hx
  let e := basis d ⟨0,by omega⟩
  have he : ‖e‖ = 1 := basis_unit _
  let v := (B+K+1) • e
  have hn : ‖v‖ = B+K+1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),he,mul_one]
  obtain ⟨y,hy,hd⟩ := hh v
  exact ⟨y,hy,by linarith only [dist_triangle v y 0,dist_zero_right y,dist_zero_right v,hd,hn]⟩

#print axioms period_examples
end Sharpness.Packing.Horizon.Crystal

namespace Sharpness.Packing.Horizon.Crystal
open Rigid Angular Strain
variable {d : ℕ}

theorem arithmetic_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)),
      P.r = unitRadius d ∧ Arithmetic P f X ∧
      ∃ N : ℕ, 0 < N ∧ SquaredGrid (P.r^2/N) X ∧
        ∃ x ∈ X, ‖x‖ = P.r := by
  obtain ⟨_,P,f,X,hp,h⟩ := arithmetic_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  obtain ⟨N,hN,hg⟩ := h.grid
  obtain ⟨s,hs,hs'⟩ := h.witness.finite P.hr P.hr
  have hx := hs.all 0 h.rooted (by rw [norm_zero];linarith [P.hr])
  obtain ⟨x,hx',h₁,_⟩ := hs'.inward 0 (in_window.mpr ⟨hx,by rw [dist_self];exact P.hr⟩)
    (basis d ⟨0,by omega⟩) (basis_unit _)
  exact ⟨P,f,X,hp,h,N,hN,hg,x,hs.sub hx',by rwa [dist_zero_left] at h₁⟩

#print axioms arithmetic_examples
end Sharpness.Packing.Horizon.Crystal
