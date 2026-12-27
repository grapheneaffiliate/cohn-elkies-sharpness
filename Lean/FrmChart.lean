import FrmSimplex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! An orthogonal splitting into a box and a Euclidean ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


abbrev Orientation := Space 8 ≃ₗᵢ[ℝ] Space 8

def axis (e : Orientation) (i : Fin 8) : Space 8 :=
  e.symm (EuclideanSpace.single i 1)

theorem coord (e : Orientation) (i : Fin 8) (x : Space 8) :
    ⟪axis e i,x⟫ = e x i := by
  rw [← e.inner_map_map]
  simp [axis,EuclideanSpace.inner_single_left]

theorem axis_pair (e : Orientation) (i j : Fin 8) :
    ⟪axis e i,axis e j⟫ = if i = j then (1:ℝ) else 0 := by
  rw [coord]
  simp [axis]

theorem axis_norm (e : Orientation) (i : Fin 8) : ‖axis e i‖ = 1 := by
  simp [axis]

def index (h : k + n = 8) (i : Fin k) : Fin 8 :=
  ⟨i,by omega⟩

def splitMap (h : k + n = 8) (e : Orientation) :
    Space 8 ≃ₗᵢ[ℝ] WithLp 2 (Space k × Space n) :=
  (e.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv.trans (finCongr h)).symm)).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

def box (h : k + n = 8) (e : Orientation) (x : Space 8) : Fin k → ℝ :=
  (splitMap h e x).fst.ofLp

def rest (h : k + n = 8) (e : Orientation) (x : Space 8) : Space n :=
  (splitMap h e x).snd

theorem box_eq (h : k + n = 8) (e : Orientation) (x : Space 8) (i : Fin k) :
    box h e x i = ⟪axis e (index h i), x⟫ := by
  rw [coord]
  rfl

theorem rest_nonexp (h : k + n = 8) (e : Orientation) {x y : Space 8}
    (he : box h e x = box h e y) :
    ‖rest h e x - rest h e y‖^2 = ‖x-y‖^2 := by
  have hf : (splitMap h e x).fst = (splitMap h e y).fst := by
    ext i; exact congrFun he i
  rw [← (splitMap h e).norm_map (x-y),map_sub,WithLp.prod_norm_sq_eq_of_L2]
  simp [rest,hf]

theorem split_measure (h : k + n = 8) (e : Orientation) :
    MeasurePreserving (fun x => (box h e x, rest h e x)) volume
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure (Space n))) := by
  exact ((PiLp.volume_preserving_ofLp (Fin k)).prod
    (MeasurePreserving.id (volume : Measure (Space n)))).comp
      ((WithLp.volume_preserving_ofLp (Space k) (Space n)).comp (splitMap h e).measurePreserving)


#print axioms coord
#print axioms axis_pair
#print axioms axis_norm
#print axioms box_eq
#print axioms rest_nonexp
#print axioms split_measure
end Sharpness.Packing.Frame
