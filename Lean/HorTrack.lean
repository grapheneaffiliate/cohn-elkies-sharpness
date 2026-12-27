import HorLimit

/-! Labels for finite sets of limit points exhaust every smaller fixed compact window. -/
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

structure Labels (F : Ultrafilter ι) (A : ι → Set (Space d)) (s : Finset (Space d))
    (u : ι → Space d → Space d) : Prop where
  tend : ∀ x ∈ s, Tendsto (fun i => u i x) (F:Filter ι) (𝓝 x)
  mem : ∀ᶠ i in (F:Filter ι), ∀ x ∈ s, u i x ∈ A i
  inj : ∀ᶠ i in (F:Filter ι), Set.InjOn (u i) (s : Set (Space d))

theorem labels (hs : (s:Set (Space d)) ⊆ setLimit F A) :
    ∃ u, Labels F A s u := by
  have hx : ∀ x ∈ s, ∃ v : ι → Space d, (∀ᶠ i in ν, v i ∈ A i) ∧ Tendsto v ν (𝓝 x) :=
    fun _ h => hs h
  choose! u hu ht using hx
  refine ⟨fun i x => u x i,ht,(eventually_all_finset s).mpr hu,?_⟩
  have hin : ∀ᶠ i in ν, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → u x i ≠ u y i := by
    refine (eventually_all_finset s).mpr fun x hx => (eventually_all_finset s).mpr fun y hy => ?_
    by_cases hn : x = y
    · exact Eventually.of_forall fun _ he => (he hn).elim
    exact (limit_ne (ht _ hx) (ht _ hy) hn).mono fun _ he _ => he
  exact hin.mono fun _ h _ hx _ hy he => of_not_not fun hn => h _ hx _ hy hn he

variable {u : ι → Space d → Space d}

theorem Labels.sub (h : Labels F A s u) :
    ∀ᶠ i in ν, (s.image (u i) : Set (Space d)) ⊆ A i := by
  filter_upwards [h.mem] with i hi
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hi _ hy

theorem Labels.exhaust (h : Labels F A s u) (hr : 0 < r)
    (hsep : ∀ᶠ i in ν, Separated r (A i))
    (hs : ∀ x ∈ setLimit F A, dist x c ≤ R → x ∈ s) :
    ∀ᶠ i in ν, ∀ y ∈ A i, dist y c ≤ R → y ∈ s.image (u i) := by
  by_contra hn
  have hbad : ∀ᶠ i in ν, ∃ y ∈ A i, dist y c ≤ R ∧ y ∉ s.image (u i) :=
    ((Ultrafilter.frequently_iff_eventually (f:=F)).mp
      (not_eventually.mp hn)).mono fun _ he => by simpa using he
  obtain ⟨v,hv⟩ := select_point hbad
  obtain ⟨x,hx,ht⟩ := bounded_limit (hv.mono fun _ he => he.2.1)
  have hm := hv.mono fun _ he => he.1
  have hx' := hs x ⟨v,hm,ht⟩ hx
  have he := eventual_same hr hsep (h.mem.mono fun _ he => he _ hx') hm (h.tend x hx') ht
  obtain ⟨i,h₁,h₂⟩ := (hv.and he).exists
  exact h₁.2.2 (mem_image.mpr ⟨x,hx',h₂⟩)

#print axioms labels
#print axioms Labels.exhaust
end Sharpness.Packing.Horizon
