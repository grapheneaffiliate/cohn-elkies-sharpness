import HorTrack

/-! Finite local potential inequalities survive the limit at every fixed test point. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

variable {ι : Type} {F : Ultrafilter ι} {A B : ι → Set (Space d)}
local notation "ν" => (F : Filter ι)

theorem Labels.sum_tendsto {E : Type} [NormedAddCommGroup E] {g : Space d → E}
    {u : ι → Space d → Space d} (h : Labels F A s u) (hg : Continuous g) :
    Tendsto (fun i => ∑ y ∈ s.image (u i), g y) ν (𝓝 (∑ x ∈ s, g x)) := by
  refine (tendsto_finsetSum s (fun x hx => (hg.tendsto x).comp (h.tend x hx))).congr' ?_
  filter_upwards [h.inj] with i hi
  exact (sum_image hi).symm

theorem limit_solid (hr : 0 < r) (hf : Continuous f)
    (h : ∀ᶠ i in ν, Solid r f (A i) (B i)) (hb : ∀ z, ∀ᶠ i in ν, z ∈ B i) :
    Solid r f (setLimit F A) Set.univ := by
  have hs := h.mono (fun _ h' => h'.sep)
  refine ⟨limit_sep hs,fun _ hx _ hy => limit_persist
    (h.mono fun _ h' => h'.persist) hx hy,?_⟩
  intro z _ s hsub hall
  obtain ⟨u,hu⟩ := labels hsub
  have ht := hu.sum_tendsto (g:=fun x => (f (z-x)).re) (by fun_prop)
  apply ge_of_tendsto ht
  filter_upwards [h,hb z,hu.sub,hu.exhaust hr hs hall] with i h₁ h₂ h₃ h₄
  exact h₁.lower _ h₂ _ h₃ h₄

theorem limit_supported {p : ι → Space d} {u : ι → ℝ}
    (h : ∀ᶠ i in ν, ∃ x ∈ A i, dist x (p i) ≤ u i) (ht : Tendsto p ν (𝓝 z))
    (hu : Tendsto u ν (𝓝 R)) :
    ∃ x ∈ setLimit F A, dist x z ≤ R := by
  obtain ⟨v,hv⟩ := select_point h
  have hb : ∀ᶠ i in ν, dist (v i) z ≤ R+2 := by
    filter_upwards [hv,hu.eventually (gt_mem_nhds (lt_add_one R)),
      ht.eventually (ball_mem_nhds z (by norm_num : (0:ℝ)<1))] with i hi hi' hz
    linarith [dist_triangle (v i) (p i) z,hz,hi.2]
  obtain ⟨x,_,hx⟩ := bounded_limit hb
  exact ⟨x,⟨v,hv.mono (fun _ h' => h'.1),hx⟩,
    le_of_tendsto_of_tendsto (hx.dist ht) hu (hv.mono fun _ h' => h'.2)⟩

#print axioms limit_solid
#print axioms limit_supported
end Sharpness.Packing.Horizon
