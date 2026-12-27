import FitEnergy

/-! A measurable nearest-center representative, including arbitrary finite ties. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}
variable {w : Space d → Space d} {a M : ℝ}

structure Sample (s : Finset (Space d)) (ν : Space d → Space d) : Prop where
  inside : ∀ x, s.Nonempty → ν x ∈ s
  close : ∀ x y, y ∈ s → dist x (ν x) ≤ dist x y
  outside : ∀ x, s = ∅ → ν x = 0
  comp : ∀ w : Space d → Space d, Measurable (fun x => w (ν x))

theorem sample_exists (s : Finset (Space d)) : ∃ ν, Sample s ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,fun _ hn => (not_nonempty_empty hn).elim,
      fun _ _ hy => (notMem_empty _ hy).elim,fun _ _ => rfl,fun _ => measurable_const⟩
  | @insert b t hb ih =>
    obtain ⟨ν,hν⟩ := ih
    rcases t.eq_empty_or_nonempty with e|ht
    · subst t
      refine ⟨fun _ => b,fun _ _ => by simp,?_,fun x he => by simp at he,
        fun _ => measurable_const⟩
      intro x y hy
      simp only [insert_empty_eq,mem_singleton] at hy
      rw [hy]
    let f (x : Space d) := if dist x b ≤ dist x (ν x) then b else ν x
    refine ⟨f,?_,?_,fun x he => by simp at he,?_⟩
    · intro x _
      unfold f
      split
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hν.inside _ ht)
    · intro x y hy
      unfold f
      split
      · next h =>
        rcases mem_insert.mp hy with rfl|hy
        · exact le_rfl
        · exact h.trans (hν.close _ _ hy)
      · next h =>
        rcases mem_insert.mp hy with rfl|hy
        · exact le_of_not_ge h
        · exact hν.close _ _ hy
    · intro w
      have hme : Measurable ν := hν.comp id
      have hset : MeasurableSet {x | dist x b ≤ dist x (ν x)} :=
        measurableSet_le (measurable_id.dist measurable_const) (measurable_id.dist hme)
      simp only [f,apply_ite w]
      exact Measurable.ite hset measurable_const (hν.comp w)

def nearest (s : Finset (Space d)) := Classical.choose (sample_exists s)

theorem sample (s : Finset (Space d)) : Sample s (nearest s) :=
  Classical.choose_spec (sample_exists s)

theorem Good.near (g : Good P s p R) (hz : z ∈ ball p R) :
    nearest s z ∈ s ∧ dist z (nearest s z) < P.r := by
  obtain ⟨x,hx,he⟩ := g.cover z hz
  exact ⟨(sample s).inside z ⟨x,hx⟩,((sample s).close z _ hx).trans_lt he⟩

theorem Good.identity (g : Good P s p R) (hx : x ∈ s) (hz : z ∈ ball x (P.r/2)) :
    nearest s z = x := by
  by_contra hn
  have h := g.sep ((sample s).inside z ⟨x,hx⟩) hx hn
  linarith only [h,mem_ball.mp hz,(sample s).close z _ hx,dist_triangle (nearest s z) z x,
    dist_comm z (nearest s z)]

#print axioms sample
#print axioms Good.identity
end Sharpness.Packing.Rigid
