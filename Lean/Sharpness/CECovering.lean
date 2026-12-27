import Sharpness.CENetLimit
import Sharpness.CESatNested
import Sharpness.Theta32

/-! A single covering packing at equality. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric
open scoped SchwartzMap
namespace Sharpness.Packing
open HalfMass Nested

variable {d : ℕ} {r : ℝ}

structure CoveringPacking (r : ℝ) (S : Set (Space d)) : Prop where
  sep : Separated r S
  dense : upper S = 1
  cover : ∀ z : Space d, ∃ x ∈ S, dist z x ≤ r
  persist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Persistent r (x-y)

theorem CoveringPacking.zeros {S : Set (Space d)} (h : CoveringPacking r S)
    {f : 𝓢(Space d, ℂ)} (hf : Feasible f r) (hc : cost f = 1) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f (x-y) = 0 := by
  intro x hx y hy hne
  exact persistent_zero (by rw [← dist_eq_norm]; exact h.sep hx hy hne)
    (h.persist x hx y hy hne) hf hc

theorem covering_of_unit (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (he : density d r = 1) : ∃ S : Set (Space d), CoveringPacking r S := by
  classical
  obtain ⟨R,hR,ht,hmax⟩ := radii hd hr hl
  let N (i : ℕ) := ⌊c i * vol d (R i)⌋₊ + 1
  have hn (i : ℕ) : c i * vol d (R i) < N i := by
    simpa [N] using Nat.lt_floor_add_one (c i * vol d (R i))
  have lim := net_limit (d:=d) hr R N hR
  suffices good : ∃ S : Set (Space d), Separated r S ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Persistent r (x-y)) ∧
      (∀ z : Space d, ∃ x ∈ S, dist z x ≤ r) ∧ ∃ p : ∀ i, Fin (N i) → Space d,
      (∀ i, p i ∈ Windows d (N i) r (R i)) ∧ ∀ i j, p i j ∈ S by
    obtain ⟨S,hsep,hp,hcov,p,hw,hs⟩ := good
    have hu : upper S ≤ density d r := le_iSup_of_le S (le_iSup_of_le hsep le_rfl)
    exact ⟨S,hsep,le_antisymm (hu.trans_eq he)
      (upper_one_le_of_blocks hr R c N hR ht c_pos c_lim hn S p hw hs),hcov,hp⟩
  apply lim
  intro m
  obtain ⟨s,hp,z,hcov,hz⟩ := sat_simultaneous hd hr hl he m R hR hmax
  refine ⟨s.image (fun x => x-z),?_,?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [dist_sub_right,sub_sub_sub_cancel_right]
    exact hp a ha b hb (fun h => hne (by rw [h]))
  · intro y hy
    obtain ⟨b,hb,hby⟩ := hcov y hy
    exact ⟨b-z,Finset.mem_image.mpr ⟨b,hb,rfl⟩,by
      simpa only [add_sub_cancel_right] using
        (show dist (y+z-z) (b-z) < r by rw [dist_sub_right]; exact hby)⟩
  intro i hi
  obtain ⟨t,hts,hb,hc⟩ := number_card s (R i) z
  have hle : N i ≤ t.card :=
    (Nat.floor_lt (mul_pos (c_pos i) (vpos (hR i))).le).mpr ((hz i hi).trans_eq hc)
  let q := fun a : Fin (N i) => t.equivFin.symm (Fin.castLE hle a)
  refine ⟨fun a => (q a).val-z,?_,?_⟩
  · intro a b hab
    have ha : (q a).val = (q b).val := sub_left_injective hab
    have hh := t.equivFin.symm.injective (Subtype.ext ha : q a = q b)
    exact Fin.ext (congrArg (fun j : Fin t.card => j.val) hh)
  · intro a
    refine ⟨Finset.mem_image.mpr ⟨_,hts (q a).property,rfl⟩,?_⟩
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    exact hb _ (q a).property

theorem equality_covering_iff (hd : 0 < d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔
    ∃ S : Set (Space d), CoveringPacking (unitRadius d) S := by
  rw [sharp_iff_unit d hd r hr]
  refine ⟨covering_of_unit hd (unitRadius_pos d) (lp_unit d hd),?_⟩
  rintro ⟨S,hS⟩
  have h₀ := cohn_elkies d hd _ (unitRadius_pos d)
  rw [lp_unit d hd,ENNReal.ofReal_one] at h₀
  exact le_antisymm h₀ (le_iSup_of_le S (le_iSup_of_le hS.sep hS.dense.ge))

theorem classification_via_covering (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (geom : 5 ≤ d → d ≠ 8 → d ≠ 24 → ∀ S : Set (Space d),
      CoveringPacking (unitRadius d) S → SmallEnergy d (unitRadius d))
    (finite : 8 ∣ d → 40 ≤ d → d ≤ 992 → Nonempty (Asym.ThetaCertificate d))
    (tests : d = 8 ∨ d = 24 → ApproachingTests d) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  apply Asym.classification_from_40 d hd r hr low _ finite tests
  intro h5 h8 h24 he
  have hd' : 0 < d := by omega
  obtain ⟨S,hS⟩ := covering_of_unit hd' (unitRadius_pos d) (lp_unit d hd') he
  exact geom h5 h8 h24 S hS

#print axioms CoveringPacking.zeros
#print axioms covering_of_unit
#print axioms equality_covering_iff
#print axioms classification_via_covering
end Sharpness.Packing
