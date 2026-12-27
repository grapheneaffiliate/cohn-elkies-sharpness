import Combined
import GeoConditions

/-! The local path conclusions apply to the two sharp densities. -/
set_option autoImplicit false
open Metric
open scoped Topology FourierTransform
namespace Sharpness.Packing

theorem path_examples {d : ℕ} (h : d = 8 ∨ d = 24) :
    ∃ (S : Set (Space d)) (f : Space d → ℂ) (δ : ℝ),
      EqualityData (unitRadius d) S f ∧ QuietWindows (unitRadius d) S f ∧
      ContactGeometry (unitRadius d) f δ ∧ LocalPaths (unitRadius d) f :=
  (equality_local_paths (d:=d) (by omega) (by norm_num : 0 < (1:ℝ))
    (MagicBridge.sharp h 1 one_pos)).2

theorem patch_examples {d : ℕ} (h : d = 8 ∨ d = 24) (D : ℝ) (hD : 0 < D) :
    ∃ (f : Space d → ℂ) (δ : ℝ) (N : ℕ) (L : ℝ), 0 < δ ∧ 0 < L ∧
    ∀ R : ℝ, L + unitRadius d < R →
      ∃ s : Finset (Space d), ContactPatch (unitRadius d) R (1/2) f s ∧ Gap (unitRadius d) δ s ∧
        (∃ x ∈ s, x ∈ ball (0 : Space d) (R-L)) ∧
        ∀ x ∈ s, x ∈ ball (0 : Space d) (R-L) →
        ∀ y ∈ s, dist x y ≤ D → Walk (unitRadius d) s x N y := by
  obtain ⟨_,f,δ,_,_,hc,hp⟩ := path_examples h
  obtain ⟨N,L,hL,hh⟩ := hp D hD
  refine ⟨f,δ,N,L,hc.positive,hL,?_⟩
  intro R hR
  have hr := unitRadius_pos d
  obtain ⟨s,p⟩ := hc.family R (1/2) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨x,hx,hx'⟩ := p.cover 0 (mem_ball_self (by linarith))
  exact ⟨s,p,hc.gap _ _ _ p,⟨x,hx,by rw [mem_ball,dist_comm];linarith⟩,hh _ _ _ p⟩

theorem regular_examples {d : ℕ} (h : d = 8 ∨ d = 24) :
    ∃ (S : Set (Space d)) (f : Space d → ℂ) (δ : ℝ),
      EqualityData (unitRadius d) S f ∧ QuietWindows (unitRadius d) S f ∧
      RegularGeometry (unitRadius d) f δ :=
  (equality_regular (d:=d) (by omega) (by norm_num : 0 < (1:ℝ))
    (MagicBridge.sharp h 1 one_pos)).2

open Strain in
theorem strain_examples {d : ℕ} (h : d = 8 ∨ d = 24) :
    ∃ (f : Space d → ℂ) (T η : ℝ), 0 < T ∧ 0 < η ∧ ∃ s : Finset (Space d),
      ContactPatch (unitRadius d) T (1/2) f s ∧
      ∀ S : Op d, S.toLinearMap.IsSymmetric → ‖S‖ = 1 →
      ∃ x ∈ s, ∃ y ∈ s, dist x y = unitRadius d ∧
        η < |inner ℝ (S (x-y)) (x-y)| := by
  obtain ⟨_,f,_,_,_,hg⟩ := regular_examples h
  obtain ⟨T,hT,η,hη,hc⟩ := hg.span
  obtain ⟨s,p⟩ := hg.family T (1/2) hT (by norm_num) (by norm_num)
  refine ⟨f,T,η,hT,hη,s,p,?_⟩
  intro S hs hn
  obtain ⟨x,hx,y,hy,hxy,hv⟩ := hc T _ s p 0 (by simp) S hs hn
  exact ⟨x,(in_window.mp hx).1,y,(in_window.mp hy).1,hxy,hv⟩

#print axioms regular_examples
#print axioms strain_examples
#print axioms path_examples
#print axioms patch_examples
end Sharpness.Packing
