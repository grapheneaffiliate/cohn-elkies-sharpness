import FitOne

/-! Restriction of a good patch, with enough room for contact paths and spanning. -/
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
variable {q ε a : ℝ} {f : Space d → Space d}

def margin (P : Params) : ℝ := P.T + ((P.N:ℝ)+4)*P.r

theorem margin_ge (P : Params) : 4*P.r + (P.N:ℝ)*P.r ≤ margin P := by
  unfold margin
  linarith only [P.hT]

theorem margin_large (P : Params) : 4*P.r ≤ margin P := by
  have hr := P.hr
  exact (le_add_of_nonneg_right (by positivity)).trans (margin_ge P)

theorem restrict_walk {n : ℕ} {r : ℝ} (hr : 0 < r) (h : Walk r s x n y)
    (hh : dist x c + n*r < R) : Walk r (window s c R) x n y := by
  induction h with
  | start hx => exact .start (in_window.mpr ⟨hx,by simpa using hh⟩)
  | @step n y z hp hz he ih =>
    have hb := (hp.step hz he).near hr
    rw [Nat.cast_succ] at hh hb
    exact .step (ih (by linarith)) (in_window.mpr
      ⟨hz,by linarith only [hb,hh,dist_triangle z x c]⟩) he

theorem restrict_contacts {r : ℝ} (hx : dist x c + r < R) :
    contacts r (window s c R) x = contacts r s x := by
  ext y
  rw [mem_contacts,mem_contacts,in_window]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hy,he⟩
    exact ⟨⟨hy,by linarith [dist_triangle y x c,dist_comm x y]⟩,he⟩

theorem Good.restrict (g : Good P s c R) :
    Good P (window s c R) c (R-margin P) := by
  have h₀ := margin_large P
  have hr := P.hr
  have ht : P.T ≤ margin P := le_add_of_nonneg_right (by positivity)
  have h (x : Space d) (hx : x ∈ window (window s c R) c (R-margin P)) :
      x ∈ window s c R := (in_window.mp hx).1
  refine ⟨fun _ hx _ hy => g.sep (in_window.mp hx).1 (in_window.mp hy).1,
    fun x hx y hy => g.gap x (in_window.mp hx).1 y (in_window.mp hy).1,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [mem_ball] at hz
    obtain ⟨x,hx,he⟩ := g.cover z (mem_ball.mpr (by linarith))
    exact ⟨x,in_window.mpr ⟨hx,by linarith [dist_triangle x z c,dist_comm x z]⟩,he⟩
  · intro x hx
    unfold HarmonicAt
    rw [restrict_contacts (by linarith [(in_window.mp hx).2])]
    exact g.balance _ (h _ hx)
  · intro x hx u hu
    obtain ⟨y,hy,he,hb⟩ := g.inward _ (h _ hx) u hu
    exact ⟨y,in_window.mpr ⟨hy,by
      linarith [(in_window.mp hx).2,dist_triangle y x c,dist_comm y x]⟩,he,hb⟩
  · intro x hx y hy he
    exact restrict_walk hr (g.paths x (h _ hx) y (in_window.mp hy).1 he)
      (by linarith [(in_window.mp hx).2,margin_ge P])
  · intro z hz S hS hn
    rw [mem_ball] at hz
    obtain ⟨x,hx,y,hy,hxy,hb⟩ := g.span z (mem_ball.mpr (by linarith)) S hS hn
    have sub {x : Space d} (hx : x ∈ window s z P.T) : x ∈ window (window s c R) z P.T :=
      in_window.mpr ⟨window_mono (by linarith) hx,(in_window.mp hx).2⟩
    exact ⟨x,sub hx,y,sub hy,hxy,hb⟩

#print axioms Good.restrict
end Sharpness.Packing.Rigid
