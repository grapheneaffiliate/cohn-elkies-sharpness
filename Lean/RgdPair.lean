import RgdStationary

/-! An occurrence of a forbidden pair pays a fixed amount of the Cohn–Elkies off-diagonal defect. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


structure StrictTest (r : ℝ) (f : 𝓢(Space d, ℂ)) : Prop where
  feasible : Feasible f r
  origin : (f 0).re = 1
  unit : cost f = 1
  grid : ∀ x : Space d, r ≤ ‖x‖ → f x = 0 → ∃ n : ℕ, ‖x‖^2 = 2*n

def BadPair (f : 𝓢(Space d, ℂ)) (T c : ℝ) (S : Set (Space d)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ‖x‖ < T ∧ ‖y‖ < T ∧ (f (x-y)).re < -c

theorem pair_open (hT : 0 < T) : LocalOpen r (BadPair f T c) := by
  rintro S _ ⟨x,hx,y,hy,hx',hy',hf⟩
  let U := {p : Space d × Space d |
    ‖p.1‖ < T ∧ ‖p.2‖ < T ∧ (f (p.1-p.2)).re < -c}
  have ho : IsOpen U := (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt (Complex.continuous_re.comp
        (f.continuous.comp (continuous_fst.sub continuous_snd))) continuous_const))
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho (x,y) ⟨hx',hy',hf⟩
  refine ⟨T,ε,hT,hε,fun X _ h => ?_⟩
  obtain ⟨u,hu,hux⟩ := h.1 x hx hx'
  obtain ⟨v,hv,hvy⟩ := h.1 y hy hy'
  refine ⟨u,hu,v,hv,@he (u,v) ?_⟩
  rw [mem_ball,dist_comm,Prod.dist_eq]
  exact max_lt hux hvy

theorem separate_witness {p : Space d → Space d}
    (ht : Separated (2*T) (t : Set (Space d))) (hp : ∀ z ∈ t, ‖p z-z‖ < T) :
    Set.InjOn p (t : Set (Space d)) := by
  intro z hz w hw he
  by_contra hn
  have h1 := hp z hz
  have h2 := hp w hw
  rw [← dist_eq_norm,he,dist_comm] at h1
  rw [← dist_eq_norm] at h2
  exact (ht hz hw hn).not_gt ((dist_triangle _ (p w) _).trans_lt (by linarith))

theorem pair_loss (hf : StrictTest r f) (hc : 0 < c)
    (hs : Separated r (s : Set (Space d))) (ht : Separated (2*T) (t : Set (Space d)))
    (hp : ∀ z ∈ t, ∃ x ∈ s, ∃ y ∈ s, ‖x-z‖ < T ∧ (f (x-y)).re < -c) :
    c * t.card ≤ defect f s := by
  classical
  choose! p hps hp using hp
  have hn := separate_witness (p := p) ht (fun z hz => by
    obtain ⟨_,_,h,_⟩ := hp z hz; exact h)
  rw [defect_eq,← card_image_of_injOn hn,mul_comm,← nsmul_eq_mul,← sum_const]
  have hl := loss_nonneg hf.feasible hs
  have hu : t.image p ⊆ s := image_subset_iff.mpr hps
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hu
    (fun x hx _ => sum_nonneg fun y hy => hl _ _ hx hy))
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy,_,h⟩ := hp z hz
  have hne : p z ≠ y := by
    intro he
    rw [he,sub_self,hf.origin] at h
    linarith
  apply le_trans _ (single_le_sum (f := fun y => loss f (p z) y)
    (fun w hw => hl _ _ (hps z hz) hw) hy)
  rw [loss,ite_eq_right hne]
  linarith


#print axioms pair_open
#print axioms separate_witness
#print axioms pair_loss
end Sharpness.Packing.Rigidity
