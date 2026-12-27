import CryMotion

/-! A coarse orbit for the motions with arbitrarily small rotation part. -/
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

def Tilt (O : Orth d) (q : ℝ) := ∀ x, ‖O x-x‖ ≤ q*‖x‖

def Orbit (X : Set (Space d)) (q : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : Space d, ∃ S : Motion d,
    Preserves X S ∧ Tilt S.O q ∧ dist x S.b ≤ K

theorem from_roots (h : Congruent (recenter X x) (recenter X y)) :
    ∃ S : Motion d, Preserves X S ∧ S y = x := by
  obtain ⟨O,hO⟩ := h
  let S : Motion d := ⟨O.symm,x-O.symm y⟩
  have he (z : Space d) : S z = O.symm (z-y)+x := by
    change O.symm z+(x-O.symm y) = _
    rw [map_sub]
    abel
  refine ⟨S,fun z => ?_,by rw [he,sub_self,map_zero,zero_add]⟩
  rw [he,← rec_mem,show z ∈ X ↔ z-y ∈ recenter X y from
    by rw [rec_mem,sub_add_cancel],← hO]
  constructor
  · exact fun h' => ⟨_,h',O.apply_symm_apply _⟩
  rintro ⟨u,hu,hu'⟩
  rw [← hu',O.symm_apply_apply]
  exact hu

theorem motion_cover (h : Witness P f X) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Space d, ∃ S : Motion d, Preserves X S ∧ dist x S.b ≤ K := by
  obtain ⟨D,hD,hh⟩ := h.few
  have hr := P.hr
  refine ⟨P.r+D,by positivity,fun x => ?_⟩
  obtain ⟨v,hv,hx⟩ := h.cover x
  obtain ⟨y,_,hy,hc⟩ := hh _ hv
  obtain ⟨S,hs,hS⟩ := from_roots hc
  have he := motion_dist S y 0
  rw [hS,motion_zero,dist_zero_right] at he
  exact ⟨S,hs,by linarith only [dist_triangle x v S.b,he,hy,hx]⟩

def linear (S : Motion d) : Op d := S.O.toLinearIsometry.toContinuousLinearMap

theorem linear_bound (S : Motion d) : ‖linear S‖ ≤ 1 := by
  apply (linear S).opNorm_le_bound zero_le_one
  intro x
  change ‖S.O x‖ ≤ _
  rw [S.O.norm_map,one_mul]

theorem tilt_div (h : dist (linear S) (linear T) ≤ q) : Tilt (divRight S T).O q := by
  intro x
  obtain ⟨y,rfl⟩ := T.O.surjective x
  rw [div_rot,T.O.norm_map]
  rw [dist_eq_norm] at h
  exact ((linear S - linear T).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem fine_orbit (h : Witness P f X) (hq : 0 < q) : Orbit X q := by
  classical
  obtain ⟨K,hK,hh⟩ := motion_cover h
  obtain ⟨t,_,ht,hc⟩ := (isCompact_closedBall (0:Op d) 1).finite_cover_balls (half_pos hq)
  let _ := ht.fintype
  let M := {S : Motion d // Preserves X S}
  have he (S : M) : ∃ a : t, dist (linear S.val) a.val < q/2 := by
    have h' : linear S.val ∈ closedBall (0:Op d) 1 :=
      mem_closedBall.mpr (by rw [dist_zero_right];exact linear_bound _)
    obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp (hc h')
    exact ⟨⟨a,ha⟩,mem_ball.mp ha'⟩
  choose g hg using he
  obtain ⟨D,hd,hm⟩ := bounded_reps g (fun S => ‖S.val.b‖)
  refine ⟨K+D,by positivity,fun x => ?_⟩
  obtain ⟨S,hs,hx⟩ := hh x
  obtain ⟨T,hT,heq⟩ := hm ⟨S,hs⟩
  have ha := hg ⟨S,hs⟩
  rw [heq] at ha
  have hb := hg T
  let a := (g T).val
  have hl : dist (linear S) (linear T.val) ≤ q := by
    exact (dist_triangle _ a _).trans
      (by rw [dist_comm a];exact (add_le_add ha.le hb.le).trans_eq (add_halves q))
  let U := divRight S T.val
  have hu := motion_dist U (T.val 0) 0
  rw [show U (T.val 0) = S 0 from div_apply _ _ _,motion_zero,motion_zero,motion_zero,
    dist_zero_right] at hu
  exact ⟨U,hs.div T.property,tilt_div hl,
    (dist_triangle x S.b U.b).trans (add_le_add hx (hu.le.trans hT))⟩

#print axioms fine_orbit
end Sharpness.Packing.Horizon.Crystal
