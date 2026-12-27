import Sharpness.CEMarked
import Sharpness.CEPadding
import Sharpness.CELocalGuard
import Sharpness.CEDualApprox

/-! Many separated locations with low potential violate positivity
after adding the same small positive mass at each location. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Metric Filter MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r R η δ K a : ℝ}

private theorem probe_bound {N M E A C I W : ℝ}
    (hp : 0 < δ) (hA : A ≤ 2) (hm : 0 ≤ M)
    (he : E < 5*η*N) (hc : C ≤ M*(1-δ/2)) (hi : M ≤ I)
    (hw : 0 ≤ M*A-W)
    (h : 0 ≤ E + 2*(δ/4)*(C-I) + (δ/4)^2*W) :
    δ^2*M < 40*η*N := by
  have hu : W ≤ 2*M := by linarith only [hw,mul_le_mul_of_nonneg_left hA hm]
  have hci : C-I ≤ -(M*δ/2) := by linarith only [hc,hi]
  linarith only [h,he,mul_le_mul_of_nonneg_left hu (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hci hp.le]

theorem probe_count {g : 𝓢(Space d, ℂ)} (hg : Feasible g r)
    (hn : (𝓕 g 0).re = 1) (hc : (g 0).re ≤ 2)
    (hp : 0 < δ) (s t : Finset (Space d)) (ht : Separated r (t : Set (Space d)))
    (hb : ∀ x ∈ t, x ∈ ball 0 R)
    (he : (∫ w, spectralIntegrand g s (ball 0 (R+r)) 1 w) < 5*η*s.card)
    (hu : ∀ z ∈ t, (∑ x ∈ s, (g (z-x)).re) ≤ 1-δ/2) :
    δ^2*t.card < 40*η*s.card := by
  have hi := cross_window hg R t hb
  rw [hn,mul_one] at hi
  have hsum : (∑ z ∈ t, ∑ x ∈ s, (g (z-x)).re) ≤ t.card*(1-δ/2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hu
  exact probe_bound hp hc (Nat.cast_nonneg _) he hsum hi
    (off_diagonal hg ht) (marked_energy hg s t (R+r) (δ/4))

private theorem probe_budget {V N M : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hk : 0 < K) (_hp : 0 < δ)
    (hη : η ≤ (1-a)/2) (hsmall : η ≤ ((1-a)/2)*δ^2 / (40*K))
    (hv : 0 ≤ V) (hn : 0 ≤ N) (hd : (1-η)*V < N) (hm : δ^2*M < 40*η*N) :
    a*V < N-K*M := by
  let b := (1-a)/2
  have hb : 0 < 1-b := by unfold b; linarith
  have hsl : K*M < b*N := by
    have hsmall' : η*(40*K) ≤ b*δ^2 := (le_div_iff₀ (by positivity)).mp hsmall
    apply lt_of_mul_lt_mul_left _ (sq_nonneg δ)
    linarith only [mul_le_mul_of_nonneg_right hsmall' hn,mul_lt_mul_of_pos_left hm hk]
  have hlow : a ≤ (1-b)*(1-η) := by
    have h : η ≤ b := hη
    have h' := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hb.le
    unfold b at *
    linarith only [h',sq_nonneg (1-a)]
  linarith only [hsl,mul_le_mul_of_nonneg_right hlow hv,mul_lt_mul_of_pos_left hd hb]

def truncPotential (f : Space d → ℂ) (s : Finset (Space d)) (L : ℝ) (z : Space d) : ℝ :=
  ∑ x ∈ s, if ‖z-x‖ ≤ L then (f (z-x)).re else 0

theorem low_net (hd : 0 < d) (hr : 0 < r) (hR : 0 < R)
    (hl : LP d r = 1) {U : Set (Space d)} (hs : CoveringPacking r U)
    {f : Space d → ℂ} (ha' : DualApprox r f)
    (ha : 0 < a) (ha1 : a < 1) (hk : 0 < K) (hp : 0 < δ) :
    ∃ T : ℝ, ∃ s u : Finset (Space d), (s : Set (Space d)) ⊆ U ∧
      (∀ x ∈ s, x ∈ ball 0 T) ∧ (∀ x ∈ u, x ∈ ball 0 (T+2*R)) ∧
      a * vol d R * vol d (T+2*R+R) < ((s.card:ℝ) - K*u.card) * vol d R ∧
      ∀ z ∈ ball (0 : Space d) (T+2*R), truncPotential f s (2*R+r) z < 1-δ →
        ∃ x ∈ u, dist z x < r := by
  classical
  obtain ⟨τ,hτ,hg⟩ := local_guard (d:=d) hr (by linarith : r ≤ 2*R+r) (half_pos hp)
  have ha2 : 0 < 1-a := by linarith
  let η := min (min τ (1/4)) (min ((1-a)/2) (((1-a)/2)*δ^2 / (40*K)))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨⟨hτ',h4⟩,h₁,h₂⟩ := show (η ≤ τ ∧ η ≤ 1/4) ∧ η ≤ (1-a)/2 ∧
      η ≤ ((1-a)/2)*δ^2 / (40*K) by simp only [← le_min_iff]; exact le_rfl
  obtain ⟨g,hf,hn,hc,_,hx⟩ := ha' η (2*R+r) hη
  have hU := within_windows hr hs.sep (by rw [hs.dense,hl,ENNReal.ofReal_one])
  obtain ⟨T,s,hsub,hb,hv,he⟩ := padded_background hd hr hR hl hU hη h4 hf hn hc
  have hsep : Separated r (s : Set (Space d)) := fun _ hx _ hy => hs.sep (hsub hx) (hsub hy)
  let B := {z ∈ ball (0 : Space d) (T+2*R) | truncPotential f s (2*R+r) z < 1-δ}
  obtain ⟨u,_,hu,hbu,hcov⟩ := augment_bounded (s:=∅) (B:=B) hr
    (by simp [Separated]) (isBounded_ball.subset fun _ h => h.1) (by simp)
  have hx' := hg f g hf (fun x hh => (hx x hh).trans hτ') s hsep
  have hm := probe_count hf hn (by linarith) hp s u hu (fun _ h => (hbu _ h).1) he
    (fun z hz => (hx' z).trans (by
      have hu' := (hbu z hz).2
      unfold truncPotential at hu'
      linarith only [hu']))
  refine ⟨T,s,u,hsub,hb,fun _ h => (hbu _ h).1,?_,fun z hz hh => hcov z ⟨hz,hh⟩⟩
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right (probe_budget ha ha1 hk hp h₁ h₂ ENNReal.toReal_nonneg
    (Nat.cast_nonneg _) hv hm) (ENNReal.toReal_pos
      (measure_ball_pos volume (0:Space d) hR).ne' measure_ball_lt_top.ne)

#print axioms probe_count
#print axioms low_net
end Sharpness.Packing
