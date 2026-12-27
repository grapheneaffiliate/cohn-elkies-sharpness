import CirMoment

/-! Extraction of finitely many distinct representations from the positive Fourier coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

theorem extract {ι : Type*} {P : ι → Prop} [DecidablePred P] {v c D : ℝ}
    (h : HasSum (fun i => if P i then D else 0) v) (hc : c < v) :
    ∃ s : Finset ι, (∀ i ∈ s, P i) ∧ c < s.card * D := by
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, if P i then D else 0) atTop (𝓝 v) := h
  obtain ⟨s,hs⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  refine ⟨s.filter P,fun _ hi => (mem_filter.mp hi).2,?_⟩
  simpa only [← sum_filter,sum_const,nsmul_eq_mul] using hs

theorem extract_shell (hd : 5 ≤ d) (hs : Sieve (lattice B) a x n K)
    (hR : 0 < R) (ht : ∃ i : ℤ, R^2*t - Q a x = i)
    (hc : c * R^d < (moment B a x R t).re) :
    ∃ s : Finset (Space d), (∀ y ∈ s, y ∈ lattice B ∧ Q a (x+y) = R^2*t) ∧
      c / (ZLattice.covolume (lattice B) volume * Real.exp (-t)) * R^(d-2) ≤ s.card := by
  classical
  let V := ZLattice.covolume (lattice B) volume
  have hv : 0 < V := ZLattice.covolume_pos _ volume
  obtain ⟨s,h₁,h₂⟩ := extract (P:=fun v : lattice B => Q a (x+(v:Space d)) = R^2*t)
    (moment_series hs hR ht) hc
  refine ⟨s.map (Function.Embedding.subtype _),?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact ⟨z.property,h₁ _ hz⟩
  rw [card_map,div_mul_eq_mul_div,div_le_iff₀ (mul_pos hv (Real.exp_pos _))]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < R^2)
  rw [show R^d = R^(d-2)*R^2 by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ d)]] at h₂
  unfold V
  linarith only [h₂]

#print axioms extract
#print axioms extract_shell
end Sharpness.Packing.Periodic.Circle
