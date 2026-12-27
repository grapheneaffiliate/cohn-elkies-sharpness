import StbFailure

/-! Compactness of orientations and recentering at a model point. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

abbrev Orth (d : ℕ) := Space d ≃ₗᵢ[ℝ] Space d

def op (e : Orth d) := e.toLinearIsometry.toContinuousLinearMap

theorem orth_compact (e : ℕ → Orth d) :
    ∃ (g : Orth d) (n : ℕ → ℕ), StrictMono n ∧
      Tendsto (fun i => op (e (n i))) atTop (𝓝 (op g)) := by
  have hb (i : ℕ) : op (e i) ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (e i).toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨L,_,n,hn,hL⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x:=fun i => op (e i)) hb
  have he (x : Space d) : ‖L x‖ = ‖x‖ := by
    have hc : Continuous fun A : Space d →L[ℝ] Space d => A x := by fun_prop
    have h : Tendsto (fun i => ‖op (e (n i)) x‖) atTop (𝓝 ‖L x‖) :=
      ((hc.tendsto L).comp hL).norm
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((e (n i)).norm_map x).symm))
  let f : Space d →ₗᵢ[ℝ] Space d := ⟨L.toLinearMap,he⟩
  have hf : Function.Surjective f :=
    LinearMap.surjective_of_injective (f:=L.toLinearMap) f.injective
  refine ⟨LinearIsometryEquiv.ofSurjective f hf,n,hn,?_⟩
  have heq : op (LinearIsometryEquiv.ofSurjective f hf) = L := by
    ext x
    rfl
  rwa [heq]

def copy (r : ℝ) (e : Orth d) :=
  (fun x => (r/radius d) • e x) '' (model d : Set (Space d))

theorem copy_shape (r : ℝ) (e : Orth d) : Shape r (copy r e) := by
  exact ⟨0,e,by simp [copy]⟩

theorem centered_model (h : Shape r S) (hx : x ∈ S) :
    ∃ e : Orth d, viewed x S = copy r e := by
  obtain ⟨z,e,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨e,?_⟩
  ext y
  rw [mem_viewed]
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨v-u,(model d).sub_mem hv hu,?_⟩
    dsimp only at h ⊢
    rw [map_sub,smul_sub]
    rw [← sub_eq_iff_eq_add.mpr h]
    abel
  rintro ⟨v,hv,rfl⟩
  refine ⟨v+u,(model d).add_mem hv hu,?_⟩
  dsimp only
  rw [map_add,smul_add]
  abel

theorem op_control (e g : Orth d) (x : Space d) (a : ℝ) :
    dist (a • e x) (a • g x) ≤ ‖op e - op g‖ * ‖a • e x‖ := by
  have h := (op e - op g).le_opNorm (a • x)
  change ‖e (a • x) - g (a • x)‖ ≤ _ at h
  rw [map_smul,map_smul] at h
  rw [dist_eq_norm, norm_smul a (e x),e.norm_map,← norm_smul]
  exact h

#print axioms orth_compact
#print axioms copy_shape
#print axioms centered_model
#print axioms op_control
end Sharpness.Packing.Stability
