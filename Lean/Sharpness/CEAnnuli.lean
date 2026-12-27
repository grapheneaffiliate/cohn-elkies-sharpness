import Sharpness.CESaturated

/-! Distinct distances in fixed-width annuli of a locally saturated set. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Sharpness.Packing

variable {d : ℕ} {r T : ℝ} {p q : Space d} {S : Set (Space d)}

private theorem sphere_projection (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1)
    (hT : 0 < T) {a : ℝ} (hlo : -T ≤ a) (hhi : a ≤ T) :
    ∃ z : Space d, ‖z‖ = T ∧ ⟪z,e⟫ = a := by
  have hdim : 1 < Module.rank ℝ (Space d) := by
    rw [← Module.finrank_eq_rank,show Module.finrank ℝ (Space d) = d by simp [Space]]
    exact_mod_cast (show 1 < d by omega)
  have hl : (-T) • e ∈ sphere (0 : Space d) T := by
    rw [mem_sphere,dist_zero_right,norm_smul,he,norm_neg,Real.norm_of_nonneg hT.le,mul_one]
  have hu : T • e ∈ sphere (0 : Space d) T := by
    rw [mem_sphere,dist_zero_right,norm_smul,he,Real.norm_of_nonneg hT.le,mul_one]
  have h := (isPreconnected_sphere hdim (0 : Space d) T).intermediate_value hl hu
    (f:=fun z => ⟪z,e⟫) (by fun_prop)
  have ha : a ∈ Set.Icc ⟪(-T) • e,e⟫ ⟪T • e,e⟫ := by
    simpa [real_inner_smul_left,real_inner_self_eq_norm_sq,he] using And.intro hlo hhi
  obtain ⟨z,hz,ha⟩ := h ha
  exact ⟨z,by simpa [mem_sphere] using hz,ha⟩

private theorem distance_projection {x y : Space d}
    (hp : dist x p = dist y p) (hq : dist x q = dist y q) :
    ⟪x,‖q-p‖⁻¹ • (q-p)⟫ = ⟪y,‖q-p‖⁻¹ • (q-p)⟫ := by
  rw [real_inner_smul_right,real_inner_smul_right,inner_sub_right,inner_sub_right]
  congr 1
  have h₁ := congrArg (fun a : ℝ => a^2) hp
  have h₂ := congrArg (fun a : ℝ => a^2) hq
  simp only [dist_eq_norm,norm_sub_sq_real] at h₁ h₂
  linarith only [h₁,h₂]

private theorem annulus_selected (hd : 2 ≤ d) (hr : 0 < r) (hpq : p ≠ q)
    (hT : 0 < T) (hnet : ∀ z : Space d, ‖z‖ = T → ∃ x ∈ S, dist z x ≤ r)
    (m : ℕ) (hm : r * m < T) :
    ∃ A : Finset ℝ, m < A.card^2 ∧
      ∀ a ∈ A, |a-T| ≤ r + max ‖p‖ ‖q‖ ∧ ∃ x ∈ S, a = dist x p ∨ a = dist x q := by
  classical
  let e := ‖q-p‖⁻¹ • (q-p)
  have he : ‖e‖ = 1 := by
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  let t := r + (T-r*m)/(m+1 : ℝ)
  have ht : r < t := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hm) (by positivity))
  have htm : t * m ≤ T := by
    have : t * ((m:ℝ)+1) = T+r := by
      unfold t
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
      ring
    linarith only [this,ht]
  have hproj (i : Fin (m+1)) :
      ∃ x ∈ S, |⟪x,e⟫ - (2*t*i.val-T)| ≤ r ∧ |‖x‖-T| ≤ r := by
    have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hp := hr.trans ht
    obtain ⟨z,hz,heq⟩ := sphere_projection hd he hT (a:=2*t*i.val-T)
      (by linarith only [show 0 ≤ t * i.val by positivity])
      (by linarith only [htm,mul_le_mul_of_nonneg_left hi hp.le])
    obtain ⟨x,hx,hdist⟩ := hnet z hz
    rw [dist_comm,dist_eq_norm] at hdist
    refine ⟨x,hx,?_,?_⟩
    · rw [← heq,← inner_sub_left]
      exact (abs_real_inner_le_norm (x-z) e).trans
        (show ‖x-z‖ * ‖e‖ ≤ r by rwa [he,mul_one])
    · rw [← hz]
      exact (abs_norm_sub_norm_le _ _).trans hdist
  choose x hx ha hb using hproj
  have hlt (i j : Fin (m+1)) (hij : i < j) : ⟪x i,e⟫ < ⟪x j,e⟫ := by
    have his : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    linarith only [ht,(abs_le.mp (ha i)).2,(abs_le.mp (ha j)).1,
      mul_le_mul_of_nonneg_left his (hr.trans ht).le]
  let A := (Finset.univ.image (fun i => dist (x i) p)) ∪
    (Finset.univ.image (fun i => dist (x i) q))
  refine ⟨A,?_,?_⟩
  · have hp (i : Fin (m+1)) : dist (x i) p ∈ A := by simp [A]
    have hq (i : Fin (m+1)) : dist (x i) q ∈ A := by simp [A]
    let f : Fin (m+1) → A × A := fun i => (⟨_,hp i⟩,⟨_,hq i⟩)
    have hf : Function.Injective f := by
      intro i j hij
      have h := distance_projection (p:=p) (q:=q) (x:=x i) (y:=x j)
        (congrArg (fun a : A × A => a.1.val) hij)
        (congrArg (fun a : A × A => a.2.val) hij)
      exact (show StrictMono (fun i => ⟪x i,e⟫) from fun _ _ => hlt _ _).injective h
    apply Nat.lt_of_succ_le
    simpa only [Nat.succ_eq_add_one,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,← sq] using
      Fintype.card_le_of_injective f hf
  · have bound (i : Fin (m+1)) (u : Space d) : |dist (x i) u - T| ≤ r + ‖u‖ := by
      have h := abs_dist_sub_le u 0 (x i)
      rw [dist_comm u,dist_zero_right,dist_zero_left] at h
      exact abs_le.mpr (by
        obtain ⟨h₁,h₂⟩ := abs_le.mp h
        obtain ⟨h₃,h₄⟩ := abs_le.mp (hb i)
        constructor <;> linarith)
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(bound i p).trans (by gcongr; exact le_max_left _ _),x i,hx i,Or.inl rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(bound i q).trans (by gcongr; exact le_max_right _ _),x i,hx i,Or.inr rfl⟩

theorem annulus_distances (hd : 2 ≤ d) (hr : 0 < r) (hpq : p ≠ q)
    (hT : 0 < T) (hnet : ∀ z : Space d, ‖z‖ = T → ∃ x ∈ S, dist z x ≤ r) :
    ∃ A : Finset ℝ, T ≤ r * (A.card:ℝ)^2 ∧
      ∀ a ∈ A, |a-T| ≤ r + max ‖p‖ ‖q‖ ∧ ∃ x ∈ S, a = dist x p ∨ a = dist x q := by
  let m := ⌈T/r⌉₊-1
  have ht := div_pos hT hr
  have hmc : (m:ℝ)+1 = ⌈T/r⌉₊ := by
    exact_mod_cast Nat.sub_add_cancel (Nat.ceil_pos.mpr ht)
  have hm : r * (m:ℝ) < T := by
    rw [mul_comm,← lt_div_iff₀ hr]
    linarith only [hmc,Nat.ceil_lt_add_one ht.le]
  obtain ⟨A,hA,ha⟩ := annulus_selected hd hr hpq hT hnet m hm
  refine ⟨A,?_,ha⟩
  rw [mul_comm,← div_le_iff₀ hr]
  exact (Nat.le_ceil _).trans (hmc.symm.le.trans (by exact_mod_cast Nat.succ_le_of_lt hA))

/-- Equality forces many persistent lengths in every sufficiently far annulus,
even without an attained Schwartz optimum or an infinite saturated packing. -/
theorem annulus_persistent (hd : 2 ≤ d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1) (hT : 5*r < T) :
    ∃ A : Finset ℝ, T ≤ r * (A.card:ℝ)^2 ∧
      ∀ a ∈ A, |a-T| ≤ 5*r ∧ r ≤ a ∧ ∃ v : Space d, ‖v‖ = a ∧ Persistent r v := by
  have ht : 0 < T := by linarith
  obtain ⟨s,_,_,hs,hnet⟩ := saturated_patch (d:=d) (R:=T+2*r) (a:=1/2)
    (by omega) hr hl he (by norm_num) (by norm_num) (by positivity)
  obtain ⟨p,hp,hp'⟩ := hnet 0 (by rw [mem_ball,dist_self]; linarith)
  rw [dist_zero_left] at hp'
  let e := EuclideanSpace.basisFun (Fin d) ℝ ⟨0,by omega⟩
  have he' : ‖e‖ = 1 := by simp [e]
  let z := (3*r) • e
  have hz : ‖z‖ = 3*r := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),he',mul_one]
  obtain ⟨q,hq,hq'⟩ := hnet z (by rw [mem_ball,dist_zero_right,hz]; linarith)
  have hdiff := abs_le.mp (abs_norm_sub_norm_le z q)
  rw [← dist_eq_norm,hz] at hdiff
  have hpq : p ≠ q := fun h => by rw [h] at hp'; linarith
  have hmax : max ‖p‖ ‖q‖ ≤ 4*r := max_le (by linarith) (by linarith)
  have hn (u : Space d) (hu : ‖u‖ = T) : ∃ x ∈ (s : Set (Space d)), dist u x ≤ r := by
    obtain ⟨x,hx,hx'⟩ := hnet u (by rw [mem_ball,dist_zero_right,hu]; linarith)
    exact ⟨x,hx,hx'.le⟩
  obtain ⟨A,hA,ha⟩ := annulus_distances hd hr hpq ht hn
  refine ⟨A,hA,?_⟩
  intro a ha'
  obtain ⟨hb,x,hx,hax⟩ := ha a ha'
  have hb' : |a-T| ≤ 5*r := by linarith
  have hpos : 0 < a := by linarith [(abs_le.mp hb').1]
  obtain ⟨y,hy,hay⟩ : ∃ y ∈ s, a = dist x y := hax.elim
    (fun h => ⟨p,hp,h⟩) (fun h => ⟨q,hq,h⟩)
  have hne : x ≠ y := fun h => by rw [h,dist_self] at hay; linarith
  obtain ⟨hsep,hpers⟩ := hs x hx y hy hne
  exact ⟨hb',hay.symm ▸ hsep,x-y,by rw [← dist_eq_norm,hay],hpers⟩

#print axioms annulus_distances
#print axioms annulus_persistent
end Sharpness.Packing
