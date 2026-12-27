import FitChain

/-! Recover an approximation on a larger ball from a family on overlapping small balls. -/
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

def LocalFits (s : Finset (Space d)) (f : Space d → Space d)
    (c : Space d) (R L q : ℝ) : Prop :=
  ∀ p : Space d, dist p c ≤ R → ∃ T : Motion d, Fits s f p (4*L) T q

variable {T U : Motion d}

theorem chain_moves (hL : 8*P.r ≤ L) (g : Good P s c (770*L))
    (hf : LocalFits s f c (768*L) L q)
    (hT : Fits s f c (4*L) T q) (hU : Fits s f p (4*L) U q)
    (hz : dist z c ≤ B*L)
    {n : ℕ} (hn : (n:ℝ) ≤ 768) (hp : dist p c ≤ n*L) :
    dist (T z) (U z) ≤ (n+1:ℝ)*((10+8*(B+768))*q) := by
  have hl : 0 < L := by linarith [P.hr]
  have aux {p m : Space d} {V U : Motion d} (hm : dist m c ≤ 768*L)
      (hv : Fits s f m (4*L) V q) (ha : dist p m ≤ L) (hU : Fits s f p (4*L) U q) :
      dist (V z) (U z) ≤ (10+8*(B+768))*q :=
    overlap hL (g.mono (by linarith)) ha hv hU (by linarith [dist_triangle z c m, dist_comm c m])
  induction n generalizing p U with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul]
    rw [Nat.cast_zero,zero_mul] at hp
    exact aux (by rw [dist_self];positivity) hT (by linarith) hU
  | succ n ih =>
    rw [Nat.cast_succ] at hn hp ⊢
    obtain ⟨m,ha,hm⟩ := midpoint_step hl.le (R:=n*L) (by linarith) (by positivity)
    have hm' : dist m c ≤ 768*L :=
      hm.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
    obtain ⟨V,hv⟩ := hf m hm'
    have h₁ := ih hv (by linarith) hm
    have h₂ := aux hm' hv ha hU
    linarith only [h₁,h₂,dist_triangle (T z) (V z) (U z)]

theorem glue (hL : 8*P.r ≤ L) (g : Good P s c (770*L))
    (hf : LocalFits s f c (768*L) L q) (hq : 0 ≤ q)
    (hT : Fits s f c (4*L) T q) :
    Fits s f c (768*L) T (10000000*q) := by
  intro z hz
  obtain ⟨hz,hd⟩ := in_window.mp hz
  obtain ⟨U,hu⟩ := hf z hd.le
  have he := chain_moves hL g hf hT hu hd.le (n:=768) (by norm_num) (by simpa using hd.le)
  have hh := hu z (in_window.mpr ⟨hz,by rw [dist_self];linarith [P.hr]⟩)
  norm_num at he
  linarith only [he,hh,hq,dist_triangle (f z) (U z) (T z),dist_comm (U z) (T z)]

#print axioms glue
end Sharpness.Packing.Rigid
