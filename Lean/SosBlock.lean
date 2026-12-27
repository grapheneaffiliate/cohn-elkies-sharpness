import SosRows

/-! Check an integer sum of squares once, retaining only its evaluation
and upper bounds for the later coefficient comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS

abbrev width := 2048
abbrev grid := 19
abbrev xx := X width grid 0
abbrev yy := X width grid 1
abbrev zz := X width grid 2

def join (bits : ℕ) (lo hi : ℤ) : ℤ := lo + hi * ((1:ℕ) <<< bits : ℕ)
def box (z : ℤ) (t : ℕ) : Code := ⟨z, 2^600,t⟩

def blockOk (z : ℤ) (t : ℕ) (b : Block) : Bool :=
  let p := sq3 cst xx yy zz b
  (p.z == z) && (p.deg ≤ t) && (p.mass ≤ 2^600)

def Positive (p : Code) : Prop :=
  ∀ v : Fin 3 → ℝ, ∃ a : ℝ, 0 ≤ a ∧ Good width grid v p a

theorem Good.weaken {d w n : ℕ} {v : Fin d → ℝ} {p q : Code} {a : ℝ}
    (h : Good w n v p a) (hz : p.z = q.z) (hd : p.deg ≤ q.deg) (hm : p.mass ≤ q.mass) :
    Good w n v q a := by
  obtain ⟨α,hα,c,e,he,hc,hh,ha⟩ := h
  exact ⟨α,hα,c,e,fun i => (he i).trans hd,hc.trans hm,hz.symm.trans hh,ha⟩

theorem block_spec {z : ℤ} {t : ℕ} {b : Block} (h : blockOk z t b = true) :
    Positive (box z t) := by
  simp only [blockOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  intro v
  refine ⟨_,sq3_nonneg (v 0) (v 1) (v 2) b,?_⟩
  have hx : Good width grid v xx (v 0) := good_var (0 : Fin 3)
  have hy : Good width grid v yy (v 1) := good_var (1 : Fin 3)
  have ht : Good width grid v zz (v 2) := good_var (2 : Fin 3)
  exact (hx.sq3 hy ht b).weaken h.1.1 h.1.2 h.2

theorem Positive.add {p q : Code} (hp : Positive p) (hq : Positive q) : Positive (p+q) := by
  intro v
  obtain ⟨a,ha,h⟩ := hp v
  obtain ⟨b,hb,g⟩ := hq v
  exact ⟨_,add_nonneg ha hb,h.add g⟩

#print axioms block_spec
#print axioms Positive.add
end Sharpness.Packing.CdLS
