import HolPaired
import HolLayers

/-! The negative half-space matches give one injective correspondence of the tails. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

variable {D W C : ℝ} {m : Space d → Space d}

theorem unique_mate (hs : Separated r Y) (hq : 2*q < r)
    (hx : x ∈ Y) (hy : y ∈ Y) (h₁ : dist p x ≤ q) (h₂ : dist p y ≤ q) : x = y := by
  by_contra hn
  linarith only [h₁,h₂,hs hx hy hn,hq,dist_triangle x p y,dist_comm x p]

theorem join_tails (hs : Separated r X) (ht : Separated r Y) (he : ‖e‖ = 1)
    (hd : 0 ≤ D) (hw : 0 < W) (hq : 0 < q) (hq' : q ≤ 1) (hqr : 2*q < r)
    (h : Tail e X Y D W q) (h' : Tail e Y X D W q) :
    ∃ Z m M, Pairing e X Y Z m (width W) M (D+1) := by
  let Z := {x ∈ X | ⟪e,x⟫ < -D}
  choose! m hm hn using fun x (hx : x ∈ Z) => h.initial hx.1 hx.2
  have hi : Set.InjOn m Z := by
    intro x hx y hy hxy
    exact unique_mate hs hqr hx.1 hy.1 (p:=m x)
      (by rw [dist_comm];exact hn _ hx) (by rw [hxy,dist_comm];exact hn _ hy)
  refine ⟨Z,m,growth (width W) (1+D+W)*q,width_pos hw,mul_pos (growth_pos _ _) hq,
    by positivity,fun _ hx => hx.1,?_,hi,?_,fun _ hx => (hn _ hx).trans hq',?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hm x hx
  · intro x hx
    exact hx.2.le.trans (neg_nonpos.mpr hd)
  · intro x hx
    obtain ⟨k,hk,hk'⟩ := layer_index hw hx.2
    obtain ⟨y,hy,hy'⟩ := h k x hx.1 hk
    have hq'' := (Decay.err_anti hq (Nat.zero_le k)).trans_eq (Decay.err_zero q)
    have hxy := unique_mate ht hqr (hm _ hx) hy (hn x hx) (hy'.trans hq'')
    rw [hxy]
    exact (mul_le_mul_of_nonneg_left hy' (growth_pos _ _).le).trans (wave_budget hw hq hk')
  · intro x hx
    by_contra! ht'
    exact hx.2 ⟨hx.1,by linarith⟩
  · intro y hy
    by_contra! ht'
    obtain ⟨x,hx,hd'⟩ := h'.initial hy.1 (by linarith)
    have hz : x ∈ Z := ⟨hx,by linarith only [ht',hd',hq',
      (abs_le.mp (height_change he y x)).2]⟩
    exact hy.2 ⟨x,hz,unique_mate ht hqr (hm _ hz) hy.1 (hn x hz)
      (by rwa [dist_comm])⟩

theorem tails_equal (hr : 0 < r) (hs : Separated r X) (ht : Separated r Y) (he : ‖e‖ = 1)
    (hd : 0 ≤ D) (hw : 0 < W) (hq : 0 < q) (hq' : q ≤ 1) (hqr : 2*q < r)
    (h : Tail e X Y D W q) (h' : Tail e Y X D W q)
    (φ : 𝓢(Space d,ℂ)) (a : ℝ)
    (hm : ∀ᶠ t : ℝ in 𝓝 a, signal φ e X t = signal φ e Y t) :
    series X φ = series Y φ := by
  obtain ⟨Z,m,M,hp⟩ := join_tails hs ht he hd hw hq hq' hqr h h'
  obtain ⟨H,hH,hv⟩ := hp.extend hr hs ht he φ
  have h₀ := strip_zero hp.width hH.diff hH.cont (a:=a)
    (hm.mono fun t hh => by rw [hv t,hh,sub_self])
  have h₁ := hv 0
  rw [Complex.ofReal_zero,h₀,eq_comm,sub_eq_zero] at h₁
  simpa only [signal,series,term,wave_zero,mul_one] using h₁

#print axioms tails_equal
end Boundary
end Sharpness.Packing.Horizon
