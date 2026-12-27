import StbSpace
import RgdOrbit

/-! Translations and integration of test functions are continuous. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

def shift (z : Space d) (U : Config d r) : Config d r :=
  ⟨viewed z U.pts,viewed_sep U.sep z⟩

theorem shift_add (z x : Space d) (U : Config d r) :
    shift z (shift x U) = shift (z+x) U := by
  apply Config.ext
  ext y
  simp only [shift,mem_viewed,add_assoc]

theorem move_hits (h : Hits (R+‖z‖) ε S X) :
    Hits R ε (viewed z S) (viewed z X) := by
  intro x hx hx'
  obtain ⟨y,hy,hy'⟩ := h (x+z) hx ((norm_add_le x z).trans_lt (by linarith))
  exact ⟨y-z,relative hy z,by rwa [← dist_add_right _ _ z,sub_add_cancel]⟩

theorem shift_continuous (z : Space d) : Continuous (shift (r:=r) z) := by
  apply continuous_def.mpr
  intro O ho
  apply open_iff.mpr
  intro U hu
  obtain ⟨R,ε,hR,he,h⟩ := open_iff.mp ho (shift z U) hu
  exact ⟨R+‖z‖,ε,by positivity,he,fun V hv => h _ ⟨move_hits hv.1,move_hits hv.2⟩⟩

theorem orbit_continuous (U : Config d r) : Continuous fun z => shift z U := by
  apply continuous_def.mpr
  intro O ho
  apply isOpen_iff.mpr
  intro x hx
  obtain ⟨R,ε,_,he,h⟩ := open_iff.mp ho (shift x U) hx
  refine ⟨ε,he,fun y hy => h (shift y U) ?_⟩
  have hn : dist (-x) (-y) < ε := by rw [dist_neg_neg,dist_comm]; exact hy
  simpa only [orbit,neg_neg,shift] using
    (show Close R ε (orbit U.pts (-x)) (orbit U.pts (-y)) from
      ⟨orbit_hits _ _ hn,orbit_hits _ _ (by rwa [dist_comm])⟩)

theorem continuous_observe (hr : 0 < r) {φ : Space d → ℝ} (hc : Continuous φ)
    (ht : HasCompactSupport φ) : Continuous fun U : Config d r => observe U.pts φ :=
  continuous_def.mpr fun _ ho => open_local (test_open hr hc ht ho)

#print axioms shift_add
#print axioms move_hits
#print axioms shift_continuous
#print axioms orbit_continuous
#print axioms continuous_observe
end Sharpness.Packing.Stability
