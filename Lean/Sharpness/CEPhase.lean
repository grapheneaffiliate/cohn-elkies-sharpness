import Sharpness.CEGridEnergy

/-! Physical and spectral defects versus the Gaussian phase gap. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Metric Filter
open scoped SchwartzMap Real
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

def phaseSum (s : Finset (Space d)) (b : ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, Real.exp (-π*dist x y ^ 2) * Real.cos (b*π*dist x y ^ 2)

theorem phase_gap (s : Finset (Space d)) :
    phaseSum s 0 - phaseSum s 1 = 2 * gridEnergy s := by
  unfold phaseSum gridEnergy
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : Real.cos (π*dist x y^2) = 1 - 2*Real.sin (π*dist x y^2/2)^2 := by
    have hc := Real.cos_two_mul_eq_one_sub (π*dist x y^2/2)
    rwa [show 2*(π*dist x y^2/2) = π*dist x y^2 by ring] at hc
  rw [zero_mul,zero_mul,Real.cos_zero,one_mul,he,gridKernel]
  ring

theorem even_phase (h : EvenCertificate d r) :
    ∃ S : Set (Space d), Separated r S ∧ upper S = 1 ∧
        ∀ s : Finset (Space d), (s : Set (Space d)) ⊆ S → phaseSum s 0 = phaseSum s 1 := by
  obtain ⟨L,_,_,_,hv,he,hs⟩ := h
  have hg : SquaredGrid 2 (L : Set (Space d)) := by
    intro x hx y hy _
    rw [dist_eq_norm]
    exact he _ (L.sub_mem hx hy)
  refine ⟨_,hs,lattice_upper_one L hv,fun s hsub => sub_eq_zero.mp ?_⟩
  rw [phase_gap,grid_energy_zero hg hsub,mul_zero]

theorem eight_phase :
    ∃ S : Set (Space 8), Separated (Real.sqrt 2) S ∧ upper S = 1 ∧
        ∀ s : Finset (Space 8), (s : Set (Space 8)) ⊆ S → phaseSum s 0 = phaseSum s 1 :=
  even_phase eight_lattice

theorem leech_phase :
    ∃ S : Set (Space 24), Separated 2 S ∧ upper S = 1 ∧
        ∀ s : Finset (Space 24), (s : Set (Space 24)) ⊆ S → phaseSum s 0 = phaseSum s 1 :=
  even_phase leech_lattice

theorem unit_phase : 0 < gridKernel 1 := by simp [gridKernel,Real.exp_pos]

/-- If selection fails at equality, then even a single persistent packing
has windows with arbitrarily small joint loss and uniformly positive phaseSum
gap. The lower bound is chosen before the test and window. -/
theorem simultaneous_phase_gap (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (he : density d r = 1) (hp : ¬ Patches d r) :
    ∃ S : Set (Space d), Special r S ∧ ∃ c : ℝ, 0 < c ∧
      ∀ η : ℝ, 0 < η → η ≤ 1/16 → ∃ f : 𝓢(Space d, ℂ),
      Feasible f r ∧ cost f < 1+η ∧
      ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d),
        T < R ∧ (s : Set (Space d)) ⊆ S ∧ (∀ x ∈ s, x ∈ ball 0 R) ∧
        (1-η) * vol d (R+r) < s.card ∧
        0 ≤ defect f s ∧ 0 ≤ remainder f s (ball 0 (R+r)) ∧
        defect f s + remainder f s (ball 0 (R+r)) < 5*η*s.card*(f 0).re ∧
        (s.card:ℝ)*c < phaseSum s 0 - phaseSum s 1 := by
  obtain ⟨S,hs,hu,hp'⟩ := special_packing hd hr hl he
  obtain ⟨c,hc,hh⟩ := grid_energy_gap hr hp
  obtain ⟨M,hM⟩ := eventually_atTop.1 hh
  refine ⟨S,⟨hs,hu,hp'⟩,2*c,by positivity,?_⟩
  intro η hη hη'
  obtain ⟨f,hf,hcost,h⟩ := joint_of_upper hd hr hs (by rw [hu,hl,ENNReal.ofReal_one])
    η hη (by linarith)
  rw [hl,mul_one] at hcost
  refine ⟨f,hf,hcost,?_⟩
  intro T
  obtain ⟨R,s,hR,hsub,hsep,hb,hn,hh₁,hh₂,hsum⟩ := h (max T M)
  rw [hl,mul_one] at hn
  have hbig : 15/16 * vol d R < s.card :=
    (mul_le_mul (by linarith : (15:ℝ)/16 ≤ 1-η)
      (vol_mono d (le_add_of_nonneg_right hr.le)) ENNReal.toReal_nonneg (by linarith)).trans_lt hn
  obtain ⟨hT,hM'⟩ := max_lt_iff.mp hR
  refine ⟨R,s,hT,hsub,hb,hn,hh₁,hh₂,hsum,?_⟩
  rw [phase_gap]
  linarith only [hM R hM'.le s hb hsep hbig]

#print axioms phase_gap
#print axioms even_phase
#print axioms eight_phase
#print axioms leech_phase
#print axioms unit_phase
#print axioms simultaneous_phase_gap
end Sharpness.Packing
