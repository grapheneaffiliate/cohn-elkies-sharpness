import BlkPull

/-! Cover the inner interval by consecutive complete blocks without assuming uniform lower spacing. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


variable {Z : ℝ → Prop} {ρ : ℕ → ℝ} {m n : ℕ}

structure Planks (Z : ℝ → Prop) (A D H : ℝ) (ρ : ℕ → ℝ) : Prop where
  mesh : Mesh ρ H
  piece : ∀ i, Piece Z A D H (ρ i) (ρ (i+1))

theorem planks_of_blocks (p : Blocks Z A D) :
    ∃ H ρ, 0 < H ∧ Planks Z A D H ρ := by
  obtain ⟨H,ρ,hH,hm,hp⟩ := p.partition
  exact ⟨H,ρ,hH,hm,fun i => ⟨(hp i).1,hm.gap i,(hp i).2⟩⟩

theorem Planks.segment (s : Planks Z A D H ρ) (p : Jet w f g h)
    (u : Pull Z (Pin w f) j a b) (q : Coercive A D H k ε)
    (hm : a ≤ ρ m) (hmn : m ≤ n) (hn : ρ n ≤ b) :
    k * energy g (j (ρ m)) (j (ρ n)) + ε * energy w (j (ρ m)) (j (ρ n)) ≤
      energy h (j (ρ m)) (j (ρ n)) := by
  induction n,hmn using Nat.le_induction with
  | base => simp [energy]
  | succ n hmn ih =>
    have he := ih ((s.mesh.strict (Nat.lt_succ_self n)).le.trans hn)
    have hf := q p (u.piece (s.piece n) (hm.trans (s.mesh.strict.monotone hmn)) hn)
    rw [← energy_add p.cg _ (j (ρ n)),← energy_add p.cw _ (j (ρ n)),
      ← energy_add p.last _ (j (ρ n)),mul_add,mul_add]
    linarith only [he,hf]

theorem Planks.cover (s : Planks Z A D H ρ) (p : Jet w f g h) (q : Coercive A D H k ε)
    (hk : 0 ≤ k) (hε : 0 ≤ ε) (r : Rise F a b) (ha : 0 ≤ F a)
    (u : ∀ t ∈ Set.Icc a b, Z (F t) → Pin w f t)
    (hc : a + max (ρ 0) H ≤ c) (hcx : c ≤ x) (hx : x + max (ρ 0) H ≤ b) :
    k * energy g c x + ε * energy w c x ≤ energy h a b := by
  have hp := s.mesh.first.trans_le (le_max_left (ρ 0) H)
  have h₁ : a ≤ c := by linarith only [hc,hp]
  have h₂ : x ≤ b := by linarith only [hx,hp]
  have h₃ := r.grow _ _ le_rfl (h₁.trans hcx) h₂
  obtain ⟨m,hm,hm'⟩ := s.mesh.start ha
  obtain ⟨n,hn,hn'⟩ := s.mesh.start (show 0 ≤ F x by linarith only [h₃,ha,h₁,hcx])
  have hmn : m ≤ n := s.mesh.strict.le_iff_le.mp (by linarith only [hm',hn,h₃,hc,hcx])
  have hne : ρ n ≤ F b := by linarith only [hn',hx,r.grow _ _ (h₁.trans hcx) h₂ le_rfl]
  obtain ⟨j,hu,hj⟩ := r.inverse (h₁.trans (hcx.trans h₂)) u
  have hle := s.mesh.strict.monotone hmn
  obtain ⟨h₄,e₄⟩ := hj _ ⟨hm,hle.trans hne⟩
  obtain ⟨h₅,e₅⟩ := hj _ ⟨hm.trans hle,hne⟩
  have hmc : j (ρ m) ≤ c := by
    linarith only [hm',e₄,hc,r.grow _ _ le_rfl h₄.1 h₄.2]
  have hnx : x ≤ j (ρ n) := by
    by_contra! hh
    linarith only [hn,e₅,hh,r.grow _ _ h₅.1 hh.le h₂]
  exact (add_le_add (mul_le_mul_of_nonneg_left (energy_mono p.cg hmc hnx) hk)
    (mul_le_mul_of_nonneg_left (energy_mono p.cw hmc hnx) hε)).trans
      ((s.segment p hu q hm hmn hne).trans (energy_mono p.last h₄.1 h₅.2))


#print axioms planks_of_blocks
#print axioms Planks.segment
#print axioms Planks.cover
end Sharpness.Packing.Clamp
