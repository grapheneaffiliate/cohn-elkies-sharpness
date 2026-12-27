import BlkGain

/-! Pull back a block by a monotone expanding change of variable. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


variable {Z V : ℝ → Prop}

structure Pull (Z V : ℝ → Prop) (j : ℝ → ℝ) (a b : ℝ) : Prop where
  map : ∀ x ∈ Set.Icc a b, Z x → V (j x)
  step : ∀ x y, a ≤ x → x < y → y ≤ b → j x < j y ∧ j y - j x ≤ y - x

theorem Pull.bound (p : Pull Z V j a b) (hx : a ≤ x) (hy : y ≤ b) (hle : x ≤ y)
    (hk : y ≤ x+k) : j y ≤ j x + k := by
  rcases hle.eq_or_lt with rfl|h
  · linarith
  linarith only [(p.step x y hx h hy).2,hk]

theorem Pull.chain (p : Pull Z V j a b) (s : Chain Z A x y) (hx : a ≤ x) (hy : y ≤ b) :
    Chain V A (j x) (j y) := by
  induction s with
  | start hz => exact .start (p.map _ ⟨hx,hy⟩ hz)
  | @push u z s lt gap hz ih =>
    have hu := hx.trans s.ends.2.2
    exact .push (ih (lt.le.trans hy)) (p.step u z hu lt hy).1 (p.bound hu hy lt.le gap)
      (p.map z ⟨hu.trans lt.le,hy⟩ hz)

theorem Pull.piece (p : Pull Z V j a b) (s : Piece Z A D H x y)
    (hx : a ≤ x) (hy : y ≤ b) : Piece V A D H (j x) (j y) := by
  obtain ⟨z,hz,hD,hc⟩ := s.head
  have hl := hc.ends.2.2.trans hy
  exact ⟨p.map _ ⟨hx,s.lt.le.trans hy⟩ s.start,p.bound hx hy s.lt.le s.width,
    j z,(p.step _ _ hx hz hl).1,p.bound hx hl hz.le hD,p.chain hc (hx.trans hz.le) hy⟩

structure Rise (F : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous F
  grow : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ F y - F x

theorem Rise.inverse (p : Rise F a b) (hab : a ≤ b)
    (hp : ∀ t ∈ Set.Icc a b, Z (F t) → V t) :
    ∃ j, Pull Z V j (F a) (F b) ∧
      ∀ x ∈ Set.Icc (F a) (F b), j x ∈ Set.Icc a b ∧ F (j x) = x := by
  have ex (x : ℝ) : ∃ t, x ∈ Set.Icc (F a) (F b) → t ∈ Set.Icc a b ∧ F t = x := by
    by_cases h : x ∈ Set.Icc (F a) (F b)
    · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab p.cont.continuousOn h
      exact ⟨t,fun _ => ⟨ht,he⟩⟩
    exact ⟨0,fun hx => (h hx).elim⟩
  choose j hj using ex
  refine ⟨j,⟨?_,?_⟩,hj⟩
  · intro x hx hz
    exact hp (j x) (hj x hx).1 (by rw [(hj x hx).2];exact hz)
  intro x y hx h hy
  obtain ⟨h₁,e₁⟩ := hj x ⟨hx,h.le.trans hy⟩
  obtain ⟨h₂,e₂⟩ := hj y ⟨hx.trans h.le,hy⟩
  have hs : j x < j y := by
    by_contra! he
    linarith only [h,e₁,e₂,p.grow _ _ h₂.1 he h₁.2,he]
  exact ⟨hs,by simpa only [e₁,e₂] using p.grow _ _ h₁.1 hs.le h₂.2⟩


#print axioms Pull.piece
#print axioms Rise.inverse
end Sharpness.Packing.Clamp
