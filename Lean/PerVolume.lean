import PerSupport

/-! Reciprocal covolumes and the scale constraint from an integral Gram matrix. -/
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

open Matrix

theorem zero_sum (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]
    (φ : 𝓢(Space d,ℂ)) :
    (ZLattice.covolume L volume : ℂ) * series (L : Set (Space d)) φ =
      series (dual L : Set (Space d)) (ft φ) := by
  have he := rapid_poisson L φ 0
  simp only [add_zero,phase,inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one] at he
  exact he

theorem covol_dual (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (dual L) volume * ZLattice.covolume L volume = 1 := by
  obtain ⟨r,hr,hs⟩ := positive_spacing L
  obtain ⟨φ,_,_,hp,hz⟩ := test_at (g:=fun _ : Space d => 1) continuous_const
    (w:=0) (by norm_num) hr
  have h₁ : series (L : Set (Space d)) φ = 1 := by
    change (∑' i : L, φ i) = 1
    rw [tsum_eq_single 0]
    · exact hp
    exact fun i hi => hz i (hs i.property L.zero_mem (fun he => hi (Subtype.ext he)))
  have h₂ : series (L : Set (Space d)) (ft (ft φ)) = 1 := by
    change (∑' i : L, ft (ft φ) i) = 1
    rw [tsum_eq_single 0]
    · change ft (ft φ) 0 = _
      rw [ft_reversal,neg_zero,hp]
    intro i hi
    rw [ft_reversal]
    exact hz _ (hs (L.neg_mem i.property) L.zero_mem
      (neg_ne_zero.mpr (fun he => hi (Subtype.ext he))))
  have hv := zero_sum (dual L) (ft φ)
  rw [dual_dual,← zero_sum L,h₁,h₂,mul_one] at hv
  exact_mod_cast hv

theorem step_upper [DiscreteTopology L] [IsZLattice ℝ L] (hd : 0 < d)
    (hv : ZLattice.covolume L volume = 1) (hi : IntegralAt L a) (ha : 0 < a) :
    a ≤ 1 := by
  have he : finrank ℤ L = d := by rw [ZLattice.rank ℝ L];simp [Space]
  let b := finBasisOfFinrankEq ℤ L he
  choose g hg using fun i j => hi (b i) (b i).property (b j) (b j).property
  let G := Matrix.of g
  have hm : Matrix.of (fun i j => ⟪((b i:L):Space d),((b j:L):Space d)⟫) =
      a • (Int.castRingHom ℝ).mapMatrix G := by
    ext i j
    exact hg i j
  have hh := covolume_sq_det L b
  rw [hv,one_pow,hm,Matrix.det_smul,Fintype.card_fin,← RingHom.map_det] at hh
  change 1 = a^d * (G.det:ℝ) at hh
  have hp : (0:ℝ) < G.det := pos_of_mul_pos_right (by rw [← hh];exact one_pos) (by positivity)
  have hk : (1:ℝ) ≤ G.det := by
    have hni : 0 < G.det := by exact_mod_cast hp
    exact_mod_cast Int.add_one_le_iff.mpr hni
  by_contra! hn
  have hc := one_lt_pow₀ hn hd.ne'
  linarith only [mul_le_mul_of_nonneg_left hk (pow_pos ha d).le,hh,hc]

#print axioms covol_dual
#print axioms step_upper
end Sharpness.Packing.Periodic
