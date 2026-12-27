import CirTranslate

/-! A progression satisfying the local conditions yields a translated form with the required complete sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem make_sieve (hf : Form L a) (hb : Form (dual L) b) (he : a*b = N) (hN : N ∣ n)
    (hn : 0 < n) (hc : Content L a x (n^3) G) (hu : G*U = n^3) (hd : n ∣ U) :
    Sieve L (a*U) (part (n^3) x) n (N*U) := by
  have hm : 0 < n^3 := by positivity
  have hd' : U ∣ n^3 := ⟨G,by rw [mul_comm,hu]⟩
  have hp := Nat.pos_of_dvd_of_pos hd' hm
  refine ⟨scale_form hf hp,hc.linear hm hu,?_,Nat.mul_pos (Nat.pos_of_dvd_of_pos hN hn) hp,
    ?_,?_,hc.unit hm hu hd⟩
  · intro y hy
    have hby := hb.to_dual hy
    rw [dual_dual] at hby
    refine ⟨b • y,hby,?_⟩
    change (a*U) • (b • y) = _
    rw [smul_smul,mul_right_comm,he,Nat.cast_mul]
  · intro p hP h
    exact (hP.dvd_mul.mp h).elim (fun h => h.trans hN) fun h =>
      hP.dvd_of_dvd_pow (h.trans hd')
  intro y hy
  obtain ⟨i,hi⟩ := hf.integral y hy
  exact Multiple.weaken (n:=U) ⟨i,by rw [scale_Q,hi]⟩ hd

theorem prepare (hf : Form L a) (hb : Form (dual L) b) (he : a*b = N) (hN : N ∣ n)
    (hn : 0 < n) (ht : T ∣ n^2) (hs : Support L n X) (hl : Local L a n T X r) :
    ∃ x ∈ X, ∃ G U : ℕ, 0 < G ∧ G*U = n^3 ∧ Multiple (n^3*G) (Q a x-r) ∧
      Sieve L (a*U) (part (n^3) x) n (N*U) := by
  obtain ⟨x,hx,hq,e,he',hd⟩ := hl
  obtain ⟨G,hG⟩ := content_exists hf (hs.sub hx) (by positivity : 0 < n^3)
  have hd' : G ∣ n^2 := (hd G (hG.dvd.trans (pow_dvd_pow n (by decide : 3 ≤ 6)))
    (by rw [B_comm];exact hG.all _ he')).trans ht
  let U := n^3/G
  have hu : G*U = n^3 := Nat.mul_div_cancel' hG.dvd
  have hu' : n ∣ U := (Nat.dvd_div_iff_mul_dvd hG.dvd).mpr (by
    simpa only [← pow_succ] using Nat.mul_dvd_mul hd' (dvd_refl n))
  have hm : n^3*G ∣ n^6 := by
    rw [show 6 = 3+3 from rfl,pow_add]
    exact Nat.mul_dvd_mul (dvd_refl (n^3)) hG.dvd
  exact ⟨x,hx,G,U,hG.pos,hu,hq.weaken hm,make_sieve hf hb he hN hn hG hu hu'⟩

#print axioms make_sieve
#print axioms prepare
end Sharpness.Packing.Periodic.Circle
