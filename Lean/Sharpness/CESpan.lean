import Sharpness.CETwo
import Sharpness.CEAttain

/-! Full rank from short displacements, including outside bounded regions. -/
set_option autoImplicit false
open scoped RealInnerProductSpace
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {r : ℝ} {S : Set (Space d)}

def shortDifferences (r : ℝ) (S : Set (Space d)) : Set (Space d) :=
  {z | ∃ x ∈ S, ∃ y ∈ S, z = x-y ∧ dist x y < 2*r}

theorem short_span (hd : 0 < d) (hr : 0 < r) (hs : Separated r S)
    (he : ENNReal.ofReal (LP d r / 2) < upper S) :
    Submodule.span ℝ (shortDifferences r S) = ⊤ := by
  let K := Submodule.span ℝ (shortDifferences r S)
  apply Submodule.orthogonal_eq_bot_iff.mp
  by_contra hn
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let v := (r/‖w‖) • w
  have hv : ‖v‖ = r := by
    have hp := norm_pos_iff.mpr hw0
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr hp).le,
      div_mul_cancel₀ _ hp.ne']
  have hk : v ∈ Kᗮ := Kᗮ.smul_mem _ hw
  obtain ⟨x,hx,y,hy,hl⟩ := differences_cover hd hr hs he v
  have ht : dist x y < 2*r := by
    rw [dist_eq_norm, ← dist_zero_right]
    have := dist_triangle_left (x-y) 0 v
    rw [dist_zero_right v] at this
    linarith
  have hm : x-y ∈ K := Submodule.subset_span ⟨x,hx,y,hy,rfl,ht⟩
  have ho := (K.mem_orthogonal v).mp hk (x-y) hm
  rw [dist_comm, dist_eq_norm] at hl
  have hh := norm_sub_sq_real (x-y) v
  rw [ho,hv] at hh
  nlinarith [sq_nonneg ‖x-y‖, norm_nonneg (x-y-v)]

theorem short_span_outside (hd : 0 < d) (hr : 0 < r) (hs : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r)) {T : Set (Space d)}
    (hb : Bornology.IsBounded T) :
    Submodule.span ℝ (shortDifferences r (S \ T)) = ⊤ :=
  short_span hd hr (fun _ hx _ hy hn => hs hx.1 hy.1 hn)
    (by rw [upper_sdiff_bounded hd hr hs hb,he, ENNReal.ofReal_lt_ofReal_iff (lp_pos d hr)]
        exact half_lt_self (lp_pos d hr))

theorem unit_packing_iff (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔
    ∃ S : Set (Space d), Separated (unitRadius d) S ∧ upper S = 1 := by
  rw [sharp_iff_unit d hd r hr]
  constructor
  · intro h
    obtain ⟨S,hS,he⟩ := density_attained d hd _ (unitRadius_pos d)
    exact ⟨S,hS,he.trans h⟩
  · rintro ⟨S,hS,he⟩
    have hu := cohn_elkies d hd _ (unitRadius_pos d)
    rw [lp_unit d hd,ENNReal.ofReal_one] at hu
    exact le_antisymm hu (he.symm.trans_le (le_iSup_of_le S (le_iSup_of_le hS le_rfl)))

#print axioms short_span
#print axioms short_span_outside
#print axioms unit_packing_iff

end Sharpness.Packing
