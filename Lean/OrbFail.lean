import OrbBehind

/-! A failed extension at arbitrarily large radii contradicts half-space uniqueness. -/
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

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {ι : Type} {F : Ultrafilter ι} {X₁ Y₁ : ι → Set (Space d)}
variable {u v : ι → Space d} {ρ : ι → ℝ} {e : Space d}
local notation "ν" => (F : Filter ι)

structure Miss (P : Params) (f : Space d → ℂ) (X Y : Set (Space d)) (x : Space d)
    (R q A W : ℝ) : Prop where
  first : Witness P f X
  second : Witness P f Y
  deep : Layers X Y R q A W
  mem : x ∈ X
  outer : ‖x‖ < R+1
  far : ∀ y ∈ Y, q < dist x y

theorem Miss.inner (h : Miss P f X Y x R q A W) : R-A ≤ ‖x‖ := by
  by_contra! he
  obtain ⟨y,hy,hd⟩ := (h.deep 0).1 _ h.mem (by simpa using he)
  rw [err_zero] at hd
  exact hd.not_gt (h.far y hy)

theorem Layers.symm (h : Layers X Y R q A W) : Layers Y X R q A W :=
  fun k => ⟨(h k).2,(h k).1⟩

theorem shifted_spectral (h : ∀ i, Witness P f (X₁ i)) (F : Ultrafilter ι)
    (u : ι → Space d) : let Z := setLimit F (fun i => recenter (X₁ i) (u i))
    Separated P.r Z ∧ Spectral (𝓕 f) Z := by
  have he : ∀ᶠ i in (F:Filter ι), Separated P.r (recenter (X₁ i) (u i)) :=
    Eventually.of_forall fun i => ((h i).centered _).sep
  exact ⟨limit_sep he,spectral_limit P.hr he (Eventually.of_forall fun i =>
    ((h i).centered _).tests)⟩

theorem no_misses (hc : Control P d q A W) (hhigh : High (𝓕 f))
    (h : ∀ i, Miss P f (X₁ i) (Y₁ i) (u i) (ρ i) q A W)
    (ht : Tendsto ρ ν atTop) : False := by
  have hu : Tendsto (fun i => ‖u i‖) ν atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (a+A))] with i hi
    linarith [(h i).inner]
  obtain ⟨e,he,hd⟩ := direction_limit hu
  obtain ⟨hs,hx⟩ := shifted_spectral (X₁:=X₁) (fun i => (h i).first) F u
  obtain ⟨hs',hy⟩ := shifted_spectral (X₁:=Y₁) (fun i => (h i).second) F u
  have ha := tail_limit hu hd (fun i => (h i).outer) (fun i => (h i).deep)
  have hb := tail_limit hu hd (fun i => (h i).outer) (fun i => (h i).deep.symm)
  have hh := halfspace P.hr hs hs' he (by linarith [hc.start]) hc.step hc.small.pos
    (by linarith [hc.small.tiny]) hc.small.sep ha hb hhigh hx hy
  have hz : (0:Space d) ∈ setLimit F (fun i => recenter (X₁ i) (u i)) :=
    ⟨fun _ => 0,Eventually.of_forall (fun i => move_root _ (h i).mem),tendsto_const_nhds⟩
  rw [hh] at hz
  obtain ⟨v,hv,hv'⟩ := hz
  have hl : 0 < q := hc.small.pos
  obtain ⟨i,h₁,h₂⟩ := (hv.and (hv'.eventually (ball_mem_nhds _ hl))).exists
  have h₃ := (h i).far _ (rec_mem.mp h₁)
  rw [dist_add_self_right] at h₃
  exact h₃.not_ge (by simpa using h₂.le)

#print axioms no_misses
end Sharpness.Packing.Horizon
