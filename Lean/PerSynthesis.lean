import PerFrequency

/-! Summation over an entire translated motif. Only active frequencies contribute. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

def sample (L : Submodule ℤ (Space d)) (s : Finset (Space d))
    (φ : 𝓢(Space d,ℂ)) (z : Space d) := ∑ p ∈ s, ∑' i : L, φ ((i:Space d)+(p+z))

theorem phase_sum (φ : 𝓢(Space d,ℂ)) (y : Space d) [DiscreteTopology L] [IsZLattice ℝ L] :
    Summable (fun i : dual L => ft φ i * phase (-(i:Space d)) y) := by
  apply Summable.of_norm_bounded (rapid_lattice (dual L) (ft φ)).norm
  intro i
  rw [norm_mul,phase_unit,mul_one]

theorem motif_poisson (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : Finset (Space d)) (φ : 𝓢(Space d,ℂ)) (z : Space d) :
    (ZLattice.covolume L volume : ℂ) * sample L s φ z =
      ∑' i : dual L, ft φ i * amp s (-(i:Space d)) * phase (-(i:Space d)) z := by
  rw [sample,mul_sum]
  simp_rw [rapid_poisson]
  have ht (p : Space d) (_ : p ∈ s) := phase_sum (L:=L) φ (p+z)
  rw [← Summable.tsum_finsetSum ht]
  refine tsum_congr fun i => ?_
  rw [amp,mul_sum,sum_mul]
  exact sum_congr rfl fun p _ => by rw [phase_add_right,mul_assoc]

theorem sample_move [DiscreteTopology L] [IsZLattice ℝ L]
    (ha : ∀ w, Active L s w → phase w z = 1) (φ : 𝓢(Space d,ℂ)) :
    sample L s φ z = sample L s φ 0 := by
  have hn : (ZLattice.covolume L volume : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos L volume).ne'
  apply mul_left_cancel₀ hn
  rw [motif_poisson,motif_poisson]
  refine tsum_congr fun i => ?_
  by_cases he : amp s (-(i:Space d)) = 0
  · rw [he,mul_zero,zero_mul,zero_mul]
  rw [ha _ ⟨(dual L).neg_mem i.property,he⟩]
  simp [phase]

theorem Reps.sample_zero (h : Reps L X s) (h₀ : 0 ∈ X)
    (hr : 0 < r) (hs : Separated r X) {φ : 𝓢(Space d,ℂ)}
    (hp : φ 0 = 1) (hz : ∀ x, r ≤ dist x 0 → φ x = 0) : sample L s φ 0 = 1 := by
  have he := h.series_eq (g:=φ) (rapid_summable hr hs φ)
  simp only [sample,add_zero]
  rw [← he,series,tsum_eq_single (⟨0,h₀⟩ : X)]
  · exact hp
  intro x hx
  exact hz x (hs x.property h₀ (fun e => hx (Subtype.ext e)))

theorem Reps.every (h : Reps L X s) (h₀ : 0 ∈ X) [DiscreteTopology L] [IsZLattice ℝ L]
    (hr : 0 < r) (hs : Separated r (X ∪ {x}))
    (ha : ∀ w, Active L s w → phase w (-x) = 1) : x ∈ X := by
  obtain ⟨φ,_,_,hp,hz⟩ := test_at (g:=fun _ : Space d => 1) continuous_const
    (w:=0) (by norm_num) hr
  have hh := (sample_move ha φ).trans (h.sample_zero h₀ hr
    (fun _ hu _ hv hn => hs (Or.inl hu) (Or.inl hv) hn) hp hz)
  by_contra hn
  have he : sample L s φ (-x) = 0 := by
    apply sum_eq_zero
    intro p hp'
    refine Eq.trans (b:=∑' _i : L, (0:ℂ)) (tsum_congr ?_) tsum_zero
    intro i
    refine hz _ ?_
    rw [dist_zero_right,← add_assoc,← sub_eq_add_neg,← dist_eq_norm]
    have hu := h.mem hp' i.property
    exact hs (Or.inl hu) (Or.inr rfl) (by rintro e;exact hn (e ▸ hu))
  exact one_ne_zero (hh.symm.trans he)

#print axioms motif_poisson
#print axioms Reps.every
end Sharpness.Packing.Periodic
