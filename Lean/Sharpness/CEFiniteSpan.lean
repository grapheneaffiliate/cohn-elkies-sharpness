import Sharpness.CEPairs
import Sharpness.CESpan
import Sharpness.CEGrid

/-!
# A bounded basis from a single large finite patch

A window containing more than half the linear-programming bound, with
a fixed positive margin, cannot accommodate two disjoint separated
copies even after enlargement by one separation radius. This forces the
short differences of the original patch to span the ambient space.
-/

set_option autoImplicit false
open Filter Metric
open scoped RealInnerProductSpace
namespace Sharpness.Packing

variable {d : ℕ} {r c : ℝ} {S : Set (Space d)}

theorem finite_differences_cover (hd : 0 < d) (hr : 0 < r) (hc : LP d r < 2*c) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) → c * vol d (R+r) < s.card →
      ∀ v : Space d, ‖v‖ ≤ r → ∃ x ∈ s, ∃ y ∈ s, dist v (x-y) < r := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.1 (finite_window_bound hd hr hc)
  filter_upwards [eventually_ge_atTop M] with R hR
  intro s hs hb hn v hv
  by_contra! hnone
  have h (x) (hx : x ∈ s) (y) (hy : y ∈ s) : r ≤ dist (x+v) y := by
    simpa [dist_eq_norm, sub_sub_eq_add_sub, add_comm] using hnone y hy x hx
  let t := s.image (fun x => x + v)
  have dis : Disjoint t s := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have := h z hz _ hy
    rw [dist_self] at this
    exact hr.not_ge this
  have sep : Separated r ((↑(t ∪ s)) : Set (Space d)) := by
    intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x,hxa,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hya,rfl⟩ := Finset.mem_image.mp hy
      rw [dist_add_right]
      exact hs hxa hya (fun he => hne (by rw [he]))
    · obtain ⟨x,hxa,rfl⟩ := Finset.mem_image.mp hx
      exact h _ hxa _ hy
    · obtain ⟨y,hya,rfl⟩ := Finset.mem_image.mp hy
      rw [dist_comm]
      exact h _ hya _ hx
    · exact hs hx hy hne
  have hu : ∀ x ∈ t ∪ s, x ∈ ball (0 : Space d) (R+r) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      rw [mem_ball,dist_zero_right]
      exact (norm_add_le _ _).trans_lt
        (add_lt_add_of_lt_of_le (by simpa [mem_ball] using hb z hz) hv)
    · exact ball_subset_ball (le_add_of_nonneg_right hr.le) (hb x hx)
  have hcard : t.card = s.card := Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)
  have he := hM (R+r) (hR.trans (le_add_of_nonneg_right hr.le)) _ sep hu
  rw [Finset.card_union_of_disjoint dis, hcard, Nat.cast_add] at he
  linarith only [hn,he]

theorem short_span_of_cover (hr : 0 < r)
    (h : ∀ v : Space d, ‖v‖ = r → ∃ x ∈ S, ∃ y ∈ S, dist v (x-y) < r) :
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
  obtain ⟨x,hx,y,hy,hl⟩ := h v hv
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

theorem short_basis (hs : Submodule.span ℝ (shortDifferences r S) = ⊤) :
    ∃ b : Module.Basis (Fin d) ℝ (Space d),
      ∀ i, b i ∈ hullZ S ∧ ‖b i‖ < 2*r := by
  obtain ⟨U,hU,he,hli⟩ := exists_linearIndependent ℝ (shortDifferences r S)
  have hu : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : U → Space d)) := by
    have heq : Set.range (Subtype.val : U → Space d) = U := by ext; simp
    rw [heq, he, hs]
  let b := Module.Basis.mk hli hu
  let e := b.indexEquiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  refine ⟨b.reindex e,?_⟩
  intro i
  have hm : b (e.symm i) ∈ shortDifferences r S := by
    rw [show ⇑b = Subtype.val from Module.Basis.coe_mk hli hu]
    exact hU (e.symm i).property
  obtain ⟨x,hx,y,hy,hxy,ht⟩ := hm
  rw [Module.Basis.reindex_apply, hxy]
  exact ⟨sub_mem_hullZ hx hy, by rwa [← dist_eq_norm]⟩

theorem finite_basis_lt (hd : 0 < d) (hr : 0 < r) (hc : LP d r < 2*c) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) → c * vol d (R+r) < s.card →
      ∃ b : Module.Basis (Fin d) ℝ (Space d),
        ∀ i, b i ∈ hullZ (s : Set (Space d)) ∧ ‖b i‖ < 2*r := by
  filter_upwards [finite_differences_cover hd hr hc] with R hR
  intro s hs hb hn
  exact short_basis (short_span_of_cover hr (fun v hv => hR s hs hb hn v hv.le))

theorem finite_span (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) → 1 / Real.sqrt 2 * vol d (R+r) < s.card →
      ∃ b : Module.Basis (Fin d) ℝ (Space d),
        ∀ i, b i ∈ hullZ (s : Set (Space d)) ∧ ‖b i‖ ≤ 2*r := by
  have hc : LP d r < 2*(1 / Real.sqrt 2) := by
    rw [hl, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  filter_upwards [finite_basis_lt hd hr hc] with R hR
  intro s hs hb hn
  obtain ⟨b,hb'⟩ := hR s hs hb hn
  exact ⟨b,fun i => ⟨(hb' i).1,(hb' i).2.le⟩⟩

#print axioms finite_differences_cover
#print axioms short_span_of_cover
#print axioms short_basis
#print axioms finite_basis_lt
#print axioms finite_span

end Sharpness.Packing
