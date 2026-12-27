import CryRational

/-! Clearing denominators simultaneously on the full integer hull. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

theorem rational_mul {E : Type} [AddCommGroup E] [Module ℚ E] {L : Submodule ℤ E}
    {x : E} (hx : x ∈ Submodule.span ℚ (L : Set E)) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ L := by
  refine Submodule.span_induction
    (p:=fun y _ => ∃ n : ℕ, 0 < n ∧ n • y ∈ L) ?_ ?_ ?_ ?_ hx
  · exact fun y hy => ⟨1,one_pos,by rwa [one_smul]⟩
  · exact ⟨1,one_pos,by rw [smul_zero];exact L.zero_mem⟩
  · rintro y z _ _ ⟨m,hm,h₁⟩ ⟨n,hn,h₂⟩
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm m n y]
    exact L.add_mem (L.smul_of_tower_mem n h₁) (L.smul_of_tower_mem m h₂)
  rintro q y _ ⟨n,hn,h₁⟩
  refine ⟨n*q.den,Nat.mul_pos hn q.den_pos,?_⟩
  rw [mul_smul,← Nat.cast_smul_eq_nsmul ℚ q.den,smul_smul,Rat.den_mul_eq_num,
    Int.cast_smul_eq_zsmul,smul_comm n q.num]
  exact L.smul_mem _ h₁

theorem common_mul {α E : Type} [AddCommGroup E] (s : Finset α) (g : α → E)
    (L : Submodule ℤ E) (h : ∀ a ∈ s, ∃ n : ℕ, 0 < n ∧ n • g a ∈ L) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ s, n • g a ∈ L := by
  classical
  have hh (a : α) : ∃ n : ℕ, 0 < n ∧ (a ∈ s → n • g a ∈ L) := by
    by_cases ha : a ∈ s
    · obtain ⟨n,hn,he⟩ := h a ha
      exact ⟨n,hn,fun _ => he⟩
    exact ⟨1,one_pos,fun h' => (ha h').elim⟩
  choose u hu hv using hh
  refine ⟨∏ a ∈ s, u a,prod_pos (fun a _ => hu a),fun a ha => ?_⟩
  obtain ⟨m,hm⟩ := dvd_prod_of_mem u ha
  rw [hm,mul_comm,mul_smul]
  exact L.smul_of_tower_mem m (hv a ha)

def ScaledPeriods (X : Set (Space d)) (n : ℕ) :=
  ∀ x ∈ hullZ X, n • x ∈ periods X

theorem clear_periods (h : Witness P f X) (h₀ : 0 ∈ X) :
    ∃ n : ℕ, 0 < n ∧ ScaledPeriods X n := by
  obtain ⟨s,hs,hu⟩ := finite_cover h h₀
  obtain ⟨n,hn,hh⟩ := common_mul s id (periods X)
    (fun x hx => rational_mul (in_rational_span h h₀ (hs hx)))
  have ht (x : Space d) (hx : x ∈ X) : n • x ∈ periods X := by
    obtain ⟨y,hy,he⟩ := hu x hx
    have hk := (periods X).add_mem ((periods X).smul_of_tower_mem n he) (hh y hy)
    simpa only [id_eq,← smul_add,sub_add_cancel] using hk
  refine ⟨n,hn,fun x hx => ?_⟩
  refine Submodule.span_induction (R:=ℤ) (s:=differences X)
    (p:=fun y _ => n • y ∈ periods X) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y,hy,z,hz,rfl⟩
    rw [smul_sub]
    exact (periods X).sub_mem (ht _ hy) (ht _ hz)
  · rw [smul_zero];exact (periods X).zero_mem
  · intro y z _ _ hy hz
    rw [smul_add]
    exact (periods X).add_mem hy hz
  intro m y _ hy
  rw [smul_comm]
  exact (periods X).smul_mem _ hy

#print axioms clear_periods
end Sharpness.Packing.Horizon.Crystal
