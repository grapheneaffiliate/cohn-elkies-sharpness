import HolArc

/-! A continuous boundary trace on a real interval determines a holomorphic strip function. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

def strip (b : ℝ) := {z : ℂ | -b < z.im ∧ z.im < 0}
def band (b : ℝ) := {z : ℂ | -b ≤ z.im ∧ z.im ≤ 0}

theorem strip_open (b : ℝ) : IsOpen (strip b) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem strip_convex (b : ℝ) : Convex ℝ (strip b) :=
  (convex_halfSpace_gt Complex.imLm.isLinear (-b)).inter
    (convex_halfSpace_lt Complex.imLm.isLinear 0)

theorem in_band (b : ℝ) : strip b ⊆ band b := fun _ h => ⟨h.1.le,h.2.le⟩

def pole (a r : ℝ) : ℂ := (a:ℂ) + (r:ℂ)*Complex.I

theorem pole_im (a r : ℝ) : (pole a r).im = r := by simp [pole]

theorem pole_dist (a r b : ℝ) : dist (pole a r) (pole a b) = |r-b| := by
  rw [dist_eq_norm,pole,pole,add_sub_add_left_eq_sub,← sub_mul,← Complex.ofReal_sub,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

def cap (a r : ℝ) := ball (pole a r) (2*r) ∩ {v : ℂ | v.im < 0}

theorem cap_open (a r : ℝ) : IsOpen (cap a r) :=
  isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)

theorem pole_near {v : ℂ} (hv : v ∈ closure (cap a r)) :
    dist v (pole a r) ≤ 2*r ∧ v.im ≤ 0 := by
  have h : closure (cap a r) ⊆ closedBall (pole a r) (2*r) ∩ {v : ℂ | v.im ≤ 0} :=
    closure_minimal (fun v (h' : v ∈ cap a r) => ⟨ball_subset_closedBall h'.1,(show v.im ≤ 0 from le_of_lt (show v.im < 0 from h'.2))⟩)
      (isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const))
  exact ⟨mem_closedBall.mp (h hv).1,(h hv).2⟩

theorem cap_strip (hr : 0 < r) (hb : 3*r < b) :
    closure (cap a r) ⊆ {z : ℂ | -b < z.im ∧ z.im ≤ 0} := by
  intro v hv
  obtain ⟨h₁,h₂⟩ := pole_near hv
  have h₃ := (Complex.abs_im_le_norm (v-pole a r)).trans (by rwa [← dist_eq_norm] : _ ≤ 2*r)
  rw [Complex.sub_im,pole_im] at h₃
  exact ⟨by linarith [(abs_le.mp h₃).1],h₂⟩

theorem cap_zero (hr : 0 < r) (hb : 3*r < b)
    (hd : DifferentiableOn ℂ H (strip b)) (hc : ContinuousOn H (band b))
    (he : ∀ v : ℝ, |v-a| < 3*r → H v = 0) :
    Set.EqOn H (fun _ => 0) (cap a r) := by
  have hs : cap a r ⊆ strip b := fun _ hv =>
    ⟨(cap_strip hr hb (subset_closure hv)).1,hv.2⟩
  have hh : DiffContOnCl ℂ H (cap a r) :=
    ⟨hd.mono hs,hc.mono fun _ hv =>
      ⟨(cap_strip hr hb hv).1.le,(cap_strip hr hb hv).2⟩⟩
  have hu : pole a r ∉ closure (cap a r) := by
    intro h
    have h' := (pole_near h).2
    rw [pole_im] at h'
    linarith
  have hv (v : ℂ) (h : v ∈ frontier (cap a r)) : H v = 0 ∨ 2*r ≤ dist v (pole a r) := by
    rw [(cap_open a r).frontier_eq] at h
    by_cases hm : dist v (pole a r) < 2*r
    · have hz : v.im = 0 := le_antisymm (pole_near h.1).2
        (le_of_not_gt fun he' => h.2 ⟨mem_ball.mpr hm,he'⟩)
      have ht : |v.re-a| < 3*r := by
        have he' := Complex.abs_re_le_norm (v-pole a r)
        rw [← dist_eq_norm,Complex.sub_re,show (pole a r).re=a by simp [pole]] at he'
        linarith
      have hv' : (v.re:ℂ) = v := by apply Complex.ext <;> simp [hz]
      exact Or.inl ((congrArg H hv').symm.trans (he _ ht))
    exact Or.inr (le_of_not_gt hm)
  exact fun v h => arc_vanish (isBounded_ball.subset Set.inter_subset_left)
    hh hu (by positivity) hv h (mem_ball.mp h.1)

#print axioms cap_zero
end Boundary
end Sharpness.Packing.Horizon
