import CirSupply

/-! Finite one-sided bounds for absolutely convergent sums over submodules. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}

theorem sum_le {F : Space d → ℝ} {v : ℝ} (h : HasSum (fun i : L => F i) v)
    (hs : ∀ x ∈ s, x ∈ L) (hc : ∀ x ∈ L, x ∉ s → 0 ≤ F x) :
    ∑ x ∈ s, F x ≤ v := by
  classical
  let ι : s ↪ L := ⟨fun x => ⟨x.val,hs _ x.property⟩, fun _ _ e => Subtype.ext (congrArg
    (fun x : L => x.val) e)⟩
  have hn (i : L) (hi : i ∉ s.attach.map ι) : 0 ≤ F i := by
    apply hc i i.property
    intro ht
    exact hi (mem_map.mpr ⟨⟨i,ht⟩,mem_attach _ _,rfl⟩)
  have hh := h.summable.sum_le_tsum _ hn
  rw [h.tsum_eq,sum_map] at hh
  rw [← s.sum_attach F]
  exact hh

theorem le_sum {F : Space d → ℝ} {v : ℝ} (h : HasSum (fun i : L => F i) v)
    (hs : ∀ x ∈ s, x ∈ L) (hc : ∀ x ∈ L, x ∉ s → F x ≤ 0) :
    v ≤ ∑ x ∈ s, F x := by
  have hh := sum_le (F:=fun x => -F x) h.neg hs (fun x hx hn => neg_nonneg.mpr (hc x hx hn))
  rwa [sum_neg_distrib,neg_le_neg_iff] at hh

theorem real_sum {ι : Type*} {f : ι → ℂ} {z : ℂ} (h : HasSum f z) :
    HasSum (fun i => (f i).re) z.re := Complex.reCLM.hasSum h

def diff {s : Finset (Space d)} (i : s × s) := i.1.val - i.2.val

theorem rec_sum [DiscreteTopology J] [IsZLattice ℝ J] (φ : 𝓢(Space d,ℂ)) (s : Finset (Space d)) :
    HasSum (fun w : dual J => (𝓕 φ w).re * power s (-(w:Space d)))
      (ZLattice.covolume J volume * ∑ i : s × s, (∑' j : J, φ ((j:Space d) + diff i)).re) := by
  have he (i : s × s) (_ : i ∈ univ) :
      HasSum (fun w : dual J => ft φ w * phase (-(w:Space d)) (diff i))
        ((ZLattice.covolume J volume : ℂ) * (∑' j : J, φ ((j:Space d) + diff i))) := by
    rw [rapid_poisson]
    exact (phase_sum (L:=J) _ _).hasSum
  have hv := real_sum (hasSum_sum he)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero] at hv
  rw [mul_sum]
  refine hv.congr_fun fun w => ?_
  have hp := congrArg (fun z : ℂ => (ft φ w * z).re) (power_eq s (-(w:Space d)))
  rw [mul_sum] at hp
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero] at hp
  exact hp

#print axioms sum_le
#print axioms le_sum
#print axioms rec_sum
end Sharpness.Packing.Periodic.Dilation
