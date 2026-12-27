import WinEstimate
import DilExamples

/-! Each sharp dimension provides a nonzero window with a single-side row estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


open Horizon Horizon.Crystal

theorem row_examples (hd : d = 8 ∨ d = 24) :
    ∃ f : Space d → ℂ, f 0 = 1 ∧ ∃ s c R b C, Estimate f s c R b C := by
  obtain ⟨P,f,X,L,a,b,N,n,t,_,hs⟩ := supply_examples hd
  obtain ⟨h,h'⟩ := Scene.sides (by omega) hs
  obtain ⟨ρ,A,c,S,hρ,hc,hS⟩ := radii hs.left one_pos
  have hm : Mesh (fun i => (ρ i)^2) A :=
    mesh_of_increments hρ.step (pow_pos (hρ.positive 0) 2)
      (fun i => ⟨(hρ.next i).symm.le,(hρ.next i).le⟩)
  have hz (i : ℕ) : ShellZero f ((ρ i)^2) := by
    have hp : (0:ℝ) < (S i).card := (mul_pos hc (pow_pos (hρ.positive i) _)).trans_le (hS i).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S i).card by exact_mod_cast hp)
    obtain ⟨hx',h₁,h₂⟩ := (hS i).1 _ hx
    have h₀ := hs.ambient.ar.rooted
    have hu := period_mem h₀ (hs.reps.shift hx')
    have hn : x ≠ 0 := norm_pos_iff.mp (one_pos.trans h₁)
    exact ⟨x,by rw [h₂],by simpa using hs.ambient.ar.witness.zeros hu h₀ hn⟩
  have hh := Pattern.single hρ.step le_rfl hm hz
  obtain ⟨B,hB,_,hb⟩ := available hh.toBlocks
  have hp := hρ.step
  obtain ⟨s,hs,hb'⟩ := exists_between (show 0 < B from lt_of_lt_of_le (by positivity) hB)
  exact ⟨f,h.origin,s,estimate h h' (hb s hs hb')⟩

theorem eight_row :
    ∃ f : Space 8 → ℂ, f 0 = 1 ∧ ∃ s c R b C, Estimate f s c R b C :=
  row_examples (.inl rfl)

theorem twentyfour_row :
    ∃ f : Space 24 → ℂ, f 0 = 1 ∧ ∃ s c R b C, Estimate f s c R b C :=
  row_examples (.inr rfl)


#print axioms row_examples
#print axioms eight_row
#print axioms twentyfour_row
end Sharpness.Packing.Window
