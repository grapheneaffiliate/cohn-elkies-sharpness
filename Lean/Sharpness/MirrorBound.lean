import Sharpness.MirrorStrip

/-! A rational, integrable majorant for the scaled Mellin transform on the center line. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Sharpness.Mellin.Mirror
open Complex.HadamardThreeLines

private theorem combine {T a b D W Y B V L M u : ℝ} (hT : 0 ≤ T)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < D) (hw : 0 < W) (hy : 0 < Y)
    (hB : 0 < B) (hv : 0 < V) (hl : 0 < L) (hm : 0 < M) (hu : 0 < u)
    (hs : (T*a/(b*u))^2 ≤ B / (D*W^10))
    (hp : Y^10 * (b*L)^2 ≤ W^10 * (a*M)^2)
    (hn : B*M^2 ≤ D * (V*L)^2) :
    T*Y^5 ≤ u*V := by
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at hs
  have h := mul_le_mul (mul_le_mul hs hp (by positivity) (by positivity)) hn (by positivity)
    (by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply (mul_le_mul_iff_right₀ (show 0 < a^2*D*W^10*b^2*L^2*B*M^2 by positivity)).mp
  linarith only [h]

theorem pointwise {k : ℕ} (hk : 20 ≤ k) {B A : ℝ} (hB : 0 < B) (hA : 0 < A)
    (hshape : Shape k A) (hscale : Scale k B A) (Z : ℂ → ℂ)
    (hZ : DifferentiableOn ℂ Z (verticalClosedStrip 0 1))
    (hb : BddAbove ((norm ∘ Z) '' verticalClosedStrip 0 1))
    (hzero : Z (1/2) = 0)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖Z z‖ * ‖stripPoly k z‖ ≤ B^k)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖Z z‖ ≤ 1)
    {z : ℂ} (hz : z.re = 1/2) :
    ‖Z z‖ ≤ (157/25:ℝ)*A*|z.im|/(1+A*z.im^2)^5 := by
  have hu := three_lines hk hB (removed Z) (removed_diff Z hZ)
    (removed_bdd Z hzero hZ hb)
    (fun w hw => (mul_le_mul_of_nonneg_right (removed_edge hzero (.inl hw))
      (norm_nonneg _)).trans (h0 w hw))
    (fun w hw => (removed_edge hzero (.inr hw)).trans (h1 w hw)) hz
  rw [shifted,norm_div,norm_mul,norm_mul,norm_pow,loc_center hz] at hu
  have hw := hshape (z.im^2) (sq_nonneg _)
  rw [blocks_false k hz,blocks_true k hz] at hw
  unfold Scale at hscale
  have hh := combine (norm_nonneg _) (Hpos k (by rw [hz];norm_num))
    (Hpos k (z:=2-z) (by simp [hz];norm_num))
    (stripFactor_pos k (by norm_num)) (by positivity) (by positivity)
    (by positivity) (by positivity) (cap_pos k (by norm_num)) (cap_pos k (by norm_num))
    (by positivity) hu hw hscale.le
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (8/5)*|z.im| * ‖removed Z z‖*(1+A*z.im^2)^5 :=
      mul_le_mul_of_nonneg_right (removed_middle hzero hz) (by positivity)
    _ = 8/5*|z.im| * (‖removed Z z‖*(1+A*z.im^2)^5) := by ring
    _ ≤ 8/5*|z.im| * ((197/196)^10*(373/100*A)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by linarith only [mul_nonneg hA.le (abs_nonneg z.im)]

#print axioms pointwise
end Sharpness.Mellin.Mirror
