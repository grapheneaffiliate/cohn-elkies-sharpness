import GeoConditions

/-! Translation-independent local hypotheses for matched finite configurations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}

structure Params where
  r : ℝ
  δ : ℝ
  T : ℝ
  η : ℝ
  N : ℕ
  hr : 0 < r
  hδ : 0 < δ
  hT : 0 < T
  hη : 0 < η

def HarmonicAt {E : Type*} [AddCommGroup E] (r : ℝ) (s : Finset (Space d))
    (w : Space d → E) (x : Space d) : Prop :=
  ∑ y ∈ contacts r s x, (w x - w y) = 0

def Harmonic {E : Type*} [AddCommGroup E] (r : ℝ) (s : Finset (Space d))
    (w : Space d → E) (c : Space d) (R : ℝ) : Prop :=
  ∀ x ∈ window s c R, HarmonicAt r s w x

structure Good (P : Params) (s : Finset (Space d)) (c : Space d) (R : ℝ) : Prop where
  sep : Separated P.r (s : Set (Space d))
  gap : Gap P.r P.δ s
  cover : ∀ z ∈ ball c R, ∃ x ∈ s, dist z x < P.r
  balance : Harmonic P.r s id c R
  inward : ∀ x ∈ window s c R, ∀ u : Space d, ‖u‖ = 1 →
    ∃ y ∈ s, dist x y = P.r ∧ P.δ/2 < ⟪u,y-x⟫
  paths : ∀ x ∈ window s c R, ∀ y ∈ s, dist x y ≤ 3*P.r → Walk P.r s x P.N y
  span : ∀ z ∈ ball c R, ∀ S : Op d, S.toLinearMap.IsSymmetric → ‖S‖ = 1 →
    ∃ x ∈ window s z P.T, ∃ y ∈ window s z P.T, dist x y = P.r ∧ P.η < |⟪S (x-y),x-y⟫|

theorem window_mono (h : dist p c + L ≤ R) : window s p L ⊆ window s c R := by
  intro x hx
  obtain ⟨hx,hz⟩ := in_window.mp hx
  exact in_window.mpr ⟨hx,by linarith only [h,hz,dist_triangle x p c]⟩

theorem window_ball (h : dist p c + L ≤ R) : ball p L ⊆ ball c R :=
  fun x hx => mem_ball.mpr (by linarith only [h,mem_ball.mp hx,dist_triangle x p c])

theorem Good.mono {P : Params} (g : Good P s c R) (h : dist p c + L ≤ R) : Good P s p L :=
  ⟨g.sep,g.gap,fun _ hz => g.cover _ (window_ball h hz),
    fun _ hx => g.balance _ (window_mono h hx),
    fun _ hx => g.inward _ (window_mono h hx),
    fun _ hx => g.paths _ (window_mono h hx),
    fun _ hz => g.span _ (window_ball h hz)⟩

theorem from_regular {r δ : ℝ} {f : Space d → ℂ} (hr : 0 < r)
    (hg : RegularGeometry r f δ) :
    ∃ (P : Params) (L : ℝ), P.r = r ∧ P.δ = δ ∧ 0 < L ∧
      ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
      Good P s 0 (R-L) := by
  obtain ⟨N,M,hM,hp⟩ := hg.paths (3*r) (by positivity)
  obtain ⟨T,hT,η,hη,hs⟩ := hg.span
  have hδ := hg.positive
  let L := M+r+δ+T
  refine ⟨⟨r,δ,T,η,N,hr,hδ,hT,hη⟩,L,rfl,rfl,by unfold L; positivity,?_⟩
  intro R a s h
  have hd (z : Space d) (hz : dist z 0 < R-L) : z ∈ ball (0 : Space d) (R-r) := by
    unfold L at hz
    exact mem_ball.mpr (by linarith)
  refine ⟨h.sep,hg.gap _ _ _ h,fun z hz => h.cover z (hd z (mem_ball.mp hz)),?_,?_,?_,?_⟩
  · intro x hx
    exact hg.balanced _ _ _ h x (in_window.mp hx).1 (hd _ (in_window.mp hx).2)
  · intro x hx
    have h' := (in_window.mp hx).2
    unfold L at h'
    exact hg.inward _ _ _ h x (in_window.mp hx).1 (mem_ball.mpr (by linarith))
  · intro x hx
    have h' := (in_window.mp hx).2
    unfold L at h'
    exact hp _ _ _ h x (in_window.mp hx).1 (mem_ball.mpr (by linarith))
  · intro z hz
    rw [mem_ball] at hz
    unfold L at hz
    exact hs _ _ _ h z (by linarith)

#print axioms from_regular
end Sharpness.Packing.Rigid
