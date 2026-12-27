import HorPatch

/-! Compactness for varying sets. The limit consists of all limits of bounded selections. -/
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

def setLimit (F : Ultrafilter ι) (A : ι → Set (Space d)) : Set (Space d) :=
  {x | ∃ u : ι → Space d, (∀ᶠ i in (F:Filter ι), u i ∈ A i) ∧
    Tendsto u (F:Filter ι) (𝓝 x)}

theorem bounded_limit {u : ι → Space d} (h : ∀ᶠ i in ν, dist (u i) c ≤ R) :
    ∃ x, dist x c ≤ R ∧ Tendsto u ν (𝓝 x) := by
  have hb : closedBall c R ∈ F.map u := h.mono fun _ hi => mem_closedBall.mpr hi
  obtain ⟨x,hx,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hb
  exact ⟨x,mem_closedBall.mp hx,ht⟩

theorem select_point {p : ι → Space d → Prop} (h : ∀ᶠ i in ν, ∃ x, p i x) :
    ∃ u : ι → Space d, ∀ᶠ i in ν, p i (u i) :=
  ⟨fun i => Classical.epsilon (p i),h.mono fun _ hi => Classical.epsilon_spec hi⟩

theorem limit_ne {u v : ι → Space d} (hu : Tendsto u ν (𝓝 x))
    (hv : Tendsto v ν (𝓝 y)) (h : x ≠ y) : ∀ᶠ i in ν, u i ≠ v i :=
  (hu.dist hv).eventually (lt_mem_nhds (dist_pos.mpr h)) |>.mono
    (fun _ h' => dist_pos.mp h')

theorem limit_sep (h : ∀ᶠ i in ν, Separated r (A i)) : Separated r (setLimit F A) := by
  rintro x ⟨u,hu,ht⟩ y ⟨v,hv,ht'⟩ hn
  refine ge_of_tendsto (ht.dist ht') ?_
  filter_upwards [hu,hv,h,limit_ne ht ht' hn] with i h₁ h₂ h₃ h₄
  exact h₃ h₁ h₂ h₄

theorem limit_persist (h : ∀ᶠ i in ν, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y → Persistent r (x-y))
    (hx : x ∈ setLimit F A) (hy : y ∈ setLimit F A) (hn : x ≠ y) : Persistent r (x-y) := by
  obtain ⟨u,hu,ht⟩ := hx
  obtain ⟨v,hv,ht'⟩ := hy
  intro W hW he
  have hh := (ht.sub ht').eventually (hW.mem_nhds he)
  obtain ⟨i,h₁,h₂,h₃,h₄,h₅⟩ :=
    (h.and (hu.and (hv.and ((limit_ne ht ht' hn).and hh)))).exists
  exact h₁ _ h₂ _ h₃ h₄ W hW h₅

theorem eventual_same {u v : ι → Space d} (hr : 0 < r)
    (h : ∀ᶠ i in ν, Separated r (A i))
    (hu : ∀ᶠ i in ν, u i ∈ A i) (hv : ∀ᶠ i in ν, v i ∈ A i)
    (ht : Tendsto u ν (𝓝 x)) (ht' : Tendsto v ν (𝓝 x)) :
    ∀ᶠ i in ν, u i = v i := by
  have hh := (ht.dist ht').eventually (gt_mem_nhds (by rwa [dist_self] : dist x x < r))
  filter_upwards [h,hu,hv,hh] with i ha hb hc hd
  exact of_not_not fun hn => hd.not_ge (ha hb hc hn)

#print axioms limit_sep
#print axioms limit_persist
end Sharpness.Packing.Horizon
