import GeoMark

/-! Uniform expansion of a subset when every member faces a nearby noncontact. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Boundary
variable {δ B : ℝ} {t : Finset (Space d)}

def Expands (r B g L : ℝ) (f : Space d → ℂ) :=
  ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
    ∀ t u : Finset (Space d), t ⊆ u → u ⊆ s →
    (∀ x ∈ t, x ∈ ball 0 (R-L)) →
    (∀ x ∈ t, ∀ y ∈ s, dist x y = r → y ∈ u) →
    (∀ x ∈ t, ∃ y ∈ s, y ∉ u ∧ dist x y ≤ B) → g * t.card ≤ (u.card : ℝ)

theorem expansion (hr : 0 < r) (hc : ContactGeometry r f δ) (B : ℝ) :
    ∃ g L : ℝ, 1 < g ∧ 0 < L ∧ Expands r B g L f := by
  classical
  obtain ⟨H,C,⟨_,L,hL,hcut⟩,hC,hp,hn,hu⟩ :=
    interaction hr hc.opt hc.simple hc.positive B
  obtain ⟨K,hK,hk⟩ := window_cap (d:=d) hr (2*r)
  have hK' := mul_pos hK hC
  refine ⟨1+1/(K*C),L,lt_add_of_pos_right _ (by positivity),hL,?_⟩
  intro R a s p t u ht hs hi he hw
  have hg := hc.gap _ _ _ p
  have hm (x : Space d) (hx : x ∈ t) : ∃ y ∈ s \ t, r+δ ≤ dist x y ∧ dist x y ≤ B := by
    obtain ⟨y,hy,hy',hb⟩ := hw _ hx
    have hn' : x ≠ y := fun e => hy' (e ▸ ht hx)
    refine ⟨y,mem_sdiff.mpr ⟨hy,fun h => hy' (ht h)⟩,?_,hb⟩
    exact (hg x (hs (ht hx)) y hy hn').resolve_left (fun eq => hy' (he _ hx y hy eq))
  have hrow := sum_le_sum (s:=t) fun x hx =>
    row_mark hC hp hn hu hg (ht.trans hs) hx (hm x hx)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Finset.sum_comm (s:=t) (t:=s \ t)
    (f:=edge r C)] at hrow
  have hh := hrow.trans (col_mark hr hC hk p.sep (ht.trans hs) hs he)
  have hl := hcut _ _ _ p _ (ht.trans hs) hi
  unfold cut at hl
  have hsub : ((u \ t).card : ℝ) = (u.card:ℝ) - t.card := by
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]
  rw [hsub] at hh
  have hh' : t.card / (K*C) ≤ (u.card:ℝ) - t.card :=
    (div_le_iff₀ hK').mpr ((le_add_of_nonneg_left hl).trans hh)
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith only [hh']

#print axioms expansion
end Boundary
end Sharpness.Packing
