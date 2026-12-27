import FitMate

/-! Transfer balance through the bijection on interior contact stars. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

open RigidPair
variable {q ε : ℝ} {f : Space d → Space d}

variable {t : Finset (Space d)}

open Decay
namespace Mates
variable (a : Mates P s t c R q f)
include a

theorem harmonic : Harmonic P.r (window s c R) f c (R-margin P) := by
  intro x hx
  obtain ⟨hx,hd⟩ := in_window.mp hx
  obtain ⟨hx',he⟩ := a.chosen _ hx
  have h₁ := a.small.sep
  have h₂ := margin_large P
  have h₃ := P.hr
  have h₄ : dist (f x) c + P.r + q < R := by linarith [dist_triangle (f x) x c]
  have hh := a.g.balance _ (in_window.mpr ⟨hx',by linarith [a.small.pos]⟩)
  unfold HarmonicAt at hh ⊢
  simp only [id_eq] at hh
  refine Eq.trans (b:=∑ y ∈ contacts P.r t (f x), (f x-y)) ?_ hh
  refine Finset.sum_bij (fun y _ => f y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨hy,hxy⟩ := mem_contacts.mp hy
    exact mem_contacts.mpr ⟨(a.chosen _ hy).1,(a.edge hx hy).mp hxy⟩
  · intro y hy z hz hyz
    exact a.injective (mem_contacts.mp hy).1 (mem_contacts.mp hz).1 hyz
  · intro y hy
    obtain ⟨hy,hxy⟩ := mem_contacts.mp hy
    obtain ⟨z,hz,rfl⟩ := a.onto hy (by
      linarith only [hxy,h₄,dist_triangle y (f x) c,dist_comm y (f x)])
    exact ⟨z,mem_contacts.mpr ⟨hz,(a.edge hx hz).mpr hxy⟩,rfl⟩

theorem link : Link P (window s c R) f c (R-margin P) :=
  ⟨a.h.restrict,a.harmonic,fun _ hx _ hy => (a.edge hx hy).mp⟩

theorem matched (hL : 8*P.r ≤ L) (hi : Boost P d L (1/20000000)) :
    Decay.Matched P (window s c R) f c (R-margin P) L q :=
  ⟨hL,hi,a.link,a.small.pos,a.small.tiny,fun x hx => (a.chosen x hx).2⟩

theorem center (hs : c ∈ s) (ht : c ∈ t) (hr : 0 < R) : f c = c :=
  a.unique (in_window.mpr ⟨hs,by rwa [dist_self]⟩) ht (by rw [dist_self];exact a.small.pos.le)

#print axioms matched
end Mates
end Sharpness.Packing.Rigid
