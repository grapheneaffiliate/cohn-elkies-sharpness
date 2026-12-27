import Sharpness.CEContact

/-!
# Attainment of the upper center density

Arbitrarily good large windows can be added outside a bounded separated
seed. An increasing sequence of these bounded extensions gives a single
packing with the supremal upper density. This concerns a limsup and does
not assert the existence of an ordinary density.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open Filter Metric MeasureTheory
open scoped Topology

variable {d : ℕ} {r : ℝ} {S : Set (Space d)}

private def windowRatio (S : Set (Space d)) (R : ℝ) : ENNReal :=
  (↑(S ∩ ball 0 R).encard : ENNReal) / volume (ball (0 : Space d) R)

private theorem windowRatio_mono {U : Set (Space d)} (h : S ⊆ U) (R : ℝ) :
    windowRatio S R ≤ windowRatio U R :=
  ENNReal.div_le_div_right
    (ENat.toENNReal_mono (Set.encard_le_encard (Set.inter_subset_inter h Set.Subset.rfl))) _

/-- A radial gap of width r separates the two pieces of a packing. -/
theorem separated_annulus {U : Set (Space d)} {R : ℝ}
    (hS : Separated r S) (hU : Separated r U)
    (hin : S ⊆ ball 0 R) (hout : ∀ y ∈ U, y ∉ ball 0 (R+r)) :
    Separated r (S ∪ U) := by
  have cross : ∀ x ∈ S, ∀ y ∈ U, r ≤ dist x y := by
    intro x hx y hy
    have hx' := mem_ball.mp (hin hx)
    have hy' := not_lt.mp (mt mem_ball.mpr (hout y hy))
    rw [dist_comm]
    linarith [dist_triangle y x (0 : Space d)]
  intro x hx y hy hn
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hS hx hy hn
  · exact cross x hx y hy
  · rw [dist_comm]
    exact cross y hy x hx
  · exact hU hx hy hn

private theorem extend_window (hd : 0 < d) (hr : 0 < r)
    (hS : Separated r S) (hb : Bornology.IsBounded S)
    {c : ENNReal} (hc : c < density d r) (T : ℝ) :
    ∃ U : Set (Space d), Separated r U ∧ Bornology.IsBounded U ∧
      S ⊆ U ∧ ∃ R : ℝ, T ≤ R ∧ c < windowRatio U R := by
  obtain ⟨M,hm⟩ := (isBounded_iff_subset_ball 0).mp hb
  obtain ⟨V,hv⟩ := lt_iSup_iff.mp hc
  obtain ⟨hV,hg⟩ := lt_iSup_iff.mp hv
  let W := V \ ball 0 (M+r)
  have hw : c < upper W := by
    rw [show upper W = upper V from upper_sdiff_bounded hd hr hV isBounded_ball]
    exact hg
  obtain ⟨R,hR,hcR⟩ := frequently_atTop.mp
    (frequently_lt_of_lt_limsup (u := windowRatio W) (f := atTop) (h := hw)) T
  let U := S ∪ (W ∩ ball 0 R)
  have hsep : Separated r U := separated_annulus hS
    (fun _ hx _ hy hn => hV hx.1.1 hy.1.1 hn) hm fun _ hy => hy.1.2
  refine ⟨U,hsep,hb.union (isBounded_ball.subset Set.inter_subset_right),
    Set.subset_union_left,R,hR,hcR.trans_le ?_⟩
  apply ENNReal.div_le_div_right
  apply ENat.toENNReal_mono
  exact Set.encard_le_encard fun _ hx => ⟨Or.inr hx, hx.2⟩

private theorem build_chain {α : Type*} (p : ℕ → α → α → Prop) (a : α)
    (h : ∀ n x, ∃ y, p n x y) : ∃ f : ℕ → α, f 0 = a ∧ ∀ n, p n (f n) (f (n+1)) := by
  choose F hF using h
  let f := Nat.rec (motive := fun _ => α) a F
  exact ⟨f,rfl,fun n => hF n (f n)⟩


/-- Every bounded separated seed extends to an upper-density maximizer. -/
theorem density_attained_extending (hd : 0 < d) (hr : 0 < r)
    (hS : Separated r S) (hb : Bornology.IsBounded S) :
    ∃ U : Set (Space d), S ⊆ U ∧ Separated r U ∧ upper U = density d r := by
  have ub : ∀ V : Set (Space d), Separated r V → upper V ≤ density d r :=
    fun V hV => le_iSup_of_le V (le_iSup_of_le hV le_rfl)
  by_cases hD : 0 < density d r
  case neg =>
    exact ⟨S,Set.Subset.rfl,hS,le_antisymm (ub S hS) ((not_lt.mp hD).trans bot_le)⟩
  obtain ⟨c,hmono,hc,hlim⟩ := exists_seq_strictMono_tendsto' hD
  let Seed := {A : Set (Space d) // Separated r A ∧ Bornology.IsBounded A}
  have step : ∀ n : ℕ, ∀ A : Seed, ∃ B : Seed, A.val ⊆ B.val ∧
      ∃ R : ℝ, n ≤ R ∧ c n < windowRatio B.val R := by
    intro n A
    obtain ⟨B,hs,hh,h⟩ := extend_window hd hr A.property.1 A.property.2 (hc n).2 n
    exact ⟨⟨B,hs,hh⟩,h⟩
  obtain ⟨G,hG,hG'⟩ := build_chain (fun n (A B : Seed) =>
    A.val ⊆ B.val ∧ ∃ R : ℝ, n ≤ R ∧ c n < windowRatio B.val R) ⟨S,hS,hb⟩ step
  let A : ℕ → Set (Space d) := fun n => (G n).val
  have hstep : ∀ n : ℕ, A n ⊆ A (n+1) ∧
      ∃ R : ℝ, n ≤ R ∧ c n < windowRatio (A (n+1)) R := hG'
  have hm : Monotone A := monotone_nat_of_le_succ fun n => (hstep n).1
  let U := ⋃ n, A n
  have hu : Separated r U :=
    (Set.pairwise_iUnion hm.directed_le).mpr fun n => (G n).property.1
  have hzero : A 0 = S := congrArg Subtype.val hG
  refine ⟨U,hzero.symm.subset.trans (Set.subset_iUnion A 0),hu,le_antisymm (ub U hu) ?_⟩
  refine le_of_tendsto hlim (Eventually.of_forall ?_)
  intro n
  refine le_limsup_of_frequently_le (u := windowRatio U) (frequently_atTop.mpr ?_)
  intro T
  obtain ⟨k,hk⟩ := exists_nat_gt T
  obtain ⟨R,hR,hcR⟩ := (hstep (max n k)).2
  have hT : T ≤ R := hk.le.trans ((Nat.cast_le.mpr (le_max_right _ _)).trans hR)
  refine ⟨R,hT,?_⟩
  exact (hmono.monotone (le_max_left n k)).trans
    (hcR.le.trans (windowRatio_mono (Set.subset_iUnion A _) _))

theorem density_attained (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    ∃ S : Set (Space d), Separated r S ∧ upper S = density d r := by
  obtain ⟨S,_,h⟩ := density_attained_extending hd hr
    (S := ∅) (by simp [Separated]) Bornology.isBounded_empty
  exact ⟨S,h⟩


/-- Any prescribed separated configuration inside a bounded window occurs
as the entire pattern there in some upper-density maximizer. -/
theorem density_attained_prescribed (hd : 0 < d) (hr : 0 < r) {T : Set (Space d)}
    (hT : Bornology.IsBounded T) (hST : S ⊆ T) (hS : Separated r S) :
    ∃ U : Set (Space d), U ∩ T = S ∧ Separated r U ∧ upper U = density d r := by
  obtain ⟨V,hSV,hV,hmax⟩ := density_attained_extending hd hr hS (hT.subset hST)
  let U := S ∪ (V \ T)
  have hUV : U ⊆ V := Set.union_subset hSV Set.sdiff_subset
  refine ⟨U,?_,fun _ hx _ hy hn => hV (hUV hx) (hUV hy) hn,?_⟩
  · exact Set.Subset.antisymm (fun x hx => hx.1.elim id fun h => (h.2 hx.2).elim)
      fun _ hx => ⟨Or.inl hx,hST hx⟩
  · rw [← hmax]
    exact le_antisymm (upper_mono hUV)
      ((upper_sdiff_bounded hd hr hV hT).symm.le.trans (upper_mono Set.subset_union_right))

#print axioms separated_annulus
#print axioms density_attained_extending
#print axioms density_attained
#print axioms density_attained_prescribed

end Sharpness.Packing
