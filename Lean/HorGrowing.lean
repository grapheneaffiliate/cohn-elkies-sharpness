import HorMask

/-! One growing family of exact contact patches, with asymptotically full padded density. -/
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

variable {φ : 𝓢(Space d,ℂ)}
open scoped ComplexConjugate

structure Growing (d : ℕ) (r : ℝ) (f : Space d → ℂ) where
  R : ℕ → ℝ
  s : ℕ → Finset (Space d)
  large : Tendsto R atTop atTop
  size : ∀ n, 1 ≤ R n
  patch : ∀ n, ∃ a, ContactPatch r (R n) a f (s n)
  full : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (1-ε)*vol d (R n+1+r) < (s n).card

theorem growing (hr : 0 < r) (h : ContactFamily r f) : Nonempty (Growing d r f) := by
  let η := fun n : ℕ => 1/((n:ℝ)+1)
  have he : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have haux (n : ℕ) : ∃ R : ℝ, ∃ s : Finset (Space d),
      (n:ℝ)+1 ≤ R ∧ ContactPatch r R (1-η n/4) f s ∧
       (1-η n/2)*vol d (R+1+r) < s.card := by
    have hn : 0 < η n := by unfold η;positivity
    have hn' : η n ≤ 1 := div_le_self zero_le_one (by simp)
    obtain ⟨R,hR,hv⟩ := ((eventually_ge_atTop ((n:ℝ)+1)).and
      (volume_padding d (1+r) (by positivity)
        (by linarith : 0 < 1-η n/2) (by linarith : 1-η n/2 < 1-η n/4))).exists
    obtain ⟨s,hs⟩ := h R _ (by linarith) (by linarith : 0 < 1-η n/4) (by linarith)
    rw [← add_assoc] at hv
    exact ⟨R,s,hR,hs,hv.trans hs.many⟩
  choose R s hR hp hv using haux
  have hl : Tendsto R atTop atTop := tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (fun n => (lt_add_one _).le.trans (hR _)) tendsto_natCast_atTop_atTop
  refine ⟨R,s,hl,fun n => by linarith [hR n],fun n => ⟨_,hp n⟩,?_⟩
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : 1-ε ≤ 1-η n/2)
    ENNReal.toReal_nonneg) (hv n)

namespace Growing
variable (G : Growing d r f)

theorem sep (n : ℕ) : Separated r (G.s n : Set (Space d)) := (G.patch n).choose_spec.sep

def padded (n : ℕ) := G.R n + 1 + r

theorem pad_large : Tendsto G.padded atTop atTop := by
  unfold padded
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [G.large.eventually (eventually_ge_atTop (b-1-r))] with n h
  linarith

theorem card_bound (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ((G.s n).card:ℝ) ≤ C*vol d (G.R n/2) := by
  have hv : 0 < vol d 1 :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) one_pos).ne' measure_ball_lt_top.ne
  have hc := scaleConst_pos hr d
  refine ⟨scaleConst r d * 2^d / vol d 1,by positivity,fun n => ?_⟩
  have hR := G.size n
  have hh := shell_card hr (G.sep n) hR (fun x hx => by
    simpa only [mem_closedBall,dist_zero_right] using (G.patch n).choose_spec.enclosed x hx)
  have he : vol d (G.R n/2) = (G.R n/2)^d * vol d 1 :=
    ball_vol (0:Space d) (by linarith)
  rw [he,div_pow]
  refine hh.trans_eq ?_
  field_simp

#print axioms card_bound
end Growing
#print axioms growing
end Sharpness.Packing.Horizon
