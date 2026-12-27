import HorRapid

/-! Continuity of the entire counting functional on every Schwartz test. -/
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

theorem series_limit (hr : 0 < r) (hsep : ∀ᶠ i in ν, Separated r (A i))
    (φ : 𝓢(Space d,ℂ)) :
    Tendsto (fun i => series (A i) φ) ν (𝓝 (series (setLimit F A) φ)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨R,_,ht⟩ := small_tail hr φ (show 0 < ε/4 by positivity)
  have hs := limit_sep hsep
  let s := view (setLimit F A) 0 R
  have hsub : (s:Set _) ⊆ setLimit F A := fun _ hx => ((mem_view hr hs).mp hx).1
  have hall : ∀ x ∈ setLimit F A, dist x 0 ≤ R → x ∈ s :=
    fun _ hx h' => (mem_view hr hs).mpr ⟨hx,h'⟩
  have hb := ht _ hs s hsub hall
  obtain ⟨u,hu⟩ := labels hsub
  have hm := hu.sum_tendsto φ.continuous
  filter_upwards [hsep,hu.sub,hu.exhaust hr hsep hall,
    (Metric.tendsto_nhds.mp hm _ (show 0 < ε/4 by positivity))] with i hi hj hk hl
  let a := ∑ y ∈ s.image (u i), φ y
  let b := ∑ y ∈ s, φ y
  have ha : dist (series (A i) φ) a ≤ ε/4 := ht _ hi _ hj hk
  change dist a b < ε/4 at hl
  change dist (series (setLimit F A) φ) b ≤ ε/4 at hb
  exact (dist_triangle _ a _).trans_lt (by
    linarith only [ha,hl,hb,he,dist_triangle a b (series (setLimit F A) φ),
      dist_comm b (series (setLimit F A) φ)])

abbrev ft (φ : 𝓢(Space d,ℂ)) : 𝓢(Space d,ℂ) := 𝓕 φ

def Spectral (h : Space d → ℂ) (X : Set (Space d)) :=
  ∀ φ : 𝓢(Space d,ℂ), HasCompactSupport φ →
    (∀ w ∈ tsupport φ, 0 < (h w).re) → series X (ft φ) = φ 0

theorem spectral_limit (hr : 0 < r) (hsep : ∀ᶠ i in ν, Separated r (A i))
    {h : Space d → ℂ} (hA : ∀ᶠ i in ν, Spectral h (A i)) :
    Spectral h (setLimit F A) := by
  intro φ hc hp
  exact tendsto_nhds_unique (series_limit hr hsep (𝓕 φ))
    (tendsto_const_nhds.congr' (hA.mono fun _ e => (e φ hc hp).symm))

theorem series_finite (s : Finset (Space d)) (g : Space d → ℂ) :
    series (s:Set (Space d)) g = ∑ x ∈ s, g x := Finset.tsum_subtype s g

theorem series_move (X : Set (Space d)) (O : Orth d) (c : Space d) (g : Space d → ℂ) :
    series (move O c X) g = series X (fun x => g (shift O c x)) := by
  let e := Equiv.Set.image (shift O c) X (shift_inj O c)
  exact (e.tsum_eq (fun x => g x)).symm

#print axioms spectral_limit
#print axioms series_move
end Sharpness.Packing.Horizon
