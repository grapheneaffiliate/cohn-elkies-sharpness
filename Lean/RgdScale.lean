import RgdSupport
import Sharpness.CEDensityScale
import Sharpness.CEUnit

/-! Positive dilations preserve local predicates, recurrence, and counting windows. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem count_scale (S : Set (Space d)) (ha : 0 < a) (T : ℝ) :
    number (a • S) (a*T) = number S T := by
  have hi : Function.Injective (fun x : Space d => a • x) := (HalfMass.scale ha).injective
  have hb : ball (0 : Space d) (a*T) = a • ball (0 : Space d) T := by
    rw [smul_ball ha.ne', smul_zero, Real.norm_of_nonneg ha.le]
  unfold number Set.ncard
  rw [hb,← hi.encard_image (S ∩ ball (0 : Space d) T),Set.image_inter hi]
  rfl

theorem vol_scale (d : ℕ) (ha : 0 < a) (T : ℝ) : vol d (a*T) = a^d * vol d T := by
  have hb : ball (0 : Space d) (a*T) = a • ball (0 : Space d) T := by
    rw [smul_ball ha.ne', smul_zero, Real.norm_of_nonneg ha.le]
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  unfold vol
  rw [hb,Measure.addHaar_smul_of_nonneg volume ha.le,hd,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos ha d).le]

theorem Hits.scale (ha : 0 < a) (h : Hits (R/a) (ε/a) S X) :
    Hits R ε (a • S) (a • X) := by
  rintro _ ⟨x,hx,rfl⟩ hR
  rw [norm_smul,Real.norm_of_nonneg ha.le,mul_comm] at hR
  obtain ⟨y,hy,ht⟩ := h x hx ((lt_div_iff₀ ha).mpr hR)
  refine ⟨a • y,⟨y,hy,rfl⟩,?_⟩
  rw [dist_smul₀,Real.norm_of_nonneg ha.le,mul_comm]
  exact (lt_div_iff₀ ha).mp ht

theorem Close.scale (ha : 0 < a) (h : Close (R/a) (ε/a) S X) :
    Close R ε (a • S) (a • X) := ⟨h.1.scale ha,h.2.scale ha⟩

theorem LocalOpen.scale {P : Set (Space d) → Prop} (hr : 0 < r) (ha : 0 < a)
    (h : LocalOpen a P) : LocalOpen r (fun S => P ((a/r) • S)) := by
  intro S hS hp
  obtain ⟨R,ε,hR,hε,ho⟩ := h _ (separated_scale hr ha hS) hp
  refine ⟨R/(a/r),ε/(a/r),by positivity,by positivity,fun X hx hc =>
    ho _ (separated_scale hr ha hx) (hc.scale (by positivity))⟩

theorem viewed_scale (z : Space d) (a : ℝ) (S : Set (Space d)) :
    viewed (a • z) (a • S) = a • viewed z S := by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    refine ⟨y-z,relative hy z,?_⟩
    change a • y = x + a • z at hxy
    change a • (y-z) = x
    rw [smul_sub,hxy,add_sub_cancel_right]
  rintro ⟨y,hy,rfl⟩
  exact ⟨y+z,hy,smul_add a y z⟩

theorem Repeats.scale (ha : 0 < a) (hp : Repeats S) : Repeats (a • S) := by
  obtain ⟨M,hM,h⟩ := hp
  refine ⟨a*M,by positivity,fun x => ?_⟩
  obtain ⟨z,hz,ht⟩ := h (a⁻¹ • x)
  refine ⟨a • z,?_,?_⟩
  · change viewed (a • z) (a • S) = a • S
    rw [viewed_scale z a,show viewed z S = S from hz]
  calc
    _ = dist (a • a⁻¹ • x) (a • z) := by rw [smul_inv_smul₀ ha.ne']
    _ < _ := by rw [dist_smul₀,Real.norm_of_nonneg ha.le]; exact mul_lt_mul_of_pos_left ht ha


#print axioms count_scale
#print axioms vol_scale
#print axioms Hits.scale
#print axioms Close.scale
#print axioms LocalOpen.scale
#print axioms viewed_scale
#print axioms Repeats.scale
end Sharpness.Packing.Rigidity
