import CryGram

/-! A common integral grid for every pairing on the whole integer hull. -/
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

def IntegralAt (L : Submodule ℤ (Space d)) (a : ℝ) :=
  ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x,y⟫ = a * m

theorem integral_on_span (Y : Set (Space d))
    (h : ∀ x ∈ Y, ∀ y ∈ Y, ∃ m : ℤ, ⟪x,y⟫ = a*m) :
    IntegralAt (Submodule.span ℤ Y) a := by
  intro x hx y hy
  refine Submodule.span_induction₂ (R:=ℤ) (s:=Y) (t:=Y)
    (p:=fun u v _ _ => ∃ m : ℤ, ⟪u,v⟫ = a*m) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · exact fun _ _ hu hv => h _ hu _ hv
  · exact fun _ _ => ⟨0,by simp⟩
  · exact fun _ _ => ⟨0,by simp⟩
  · rintro u v w _ _ _ ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j,by rw [inner_add_left,hi,hj,Int.cast_add,mul_add]⟩
  · rintro u v w _ _ _ ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j,by rw [inner_add_right,hi,hj,Int.cast_add,mul_add]⟩
  · rintro n u v _ _ ⟨i,hi⟩
    exact ⟨n*i,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hi,Int.cast_mul];ring⟩
  rintro n u v _ _ ⟨i,hi⟩
  exact ⟨n*i,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hi,Int.cast_mul];ring⟩

theorem clear_gram (h : Witness P f X) (h₀ : 0 ∈ X) :
    ∃ N : ℕ, 0 < N ∧ IntegralAt (hullZ X) (P.r^2 / N) := by
  let _ := hull_discrete h h₀
  let _ := hull_lattice h h₀
  obtain ⟨b,hb⟩ := lattice_frame (hullZ X)
  let L := Submodule.span ℤ ({P.r^2} : Set ℝ)
  let u (ij : Fin d × Fin d) := ⟪b ij.1,b ij.2⟫
  have hm (i : Fin d) : b i ∈ hullZ X := by
    rw [← hb]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hl : ({P.r^2} : Set ℝ) ⊆ (L : Set ℝ) := Submodule.subset_span
  obtain ⟨N,hN,hu⟩ := common_mul univ u L (fun ij _ =>
    rational_mul (Submodule.span_mono (R:=ℚ) hl (rational_gram h h₀ (hm ij.1) (hm ij.2))))
  refine ⟨N,hN,?_⟩
  rw [← hb]
  apply integral_on_span
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  obtain ⟨m,he⟩ := Submodule.mem_span_singleton.mp (hu (i,j) (mem_univ _))
  change m • P.r^2 = N • ⟪b i,b j⟫ at he
  rw [zsmul_eq_mul,nsmul_eq_mul] at he
  have hp : (N:ℝ) ≠ 0 := by positivity
  refine ⟨m,?_⟩
  field_simp
  linarith only [he]

theorem IntegralAt.grid {L : Submodule ℤ (Space d)} (h : IntegralAt L a) (ha : 0 < a)
    (hx : X ⊆ (L : Set (Space d))) : SquaredGrid a X := by
  intro x h₁ y h₂ _
  have hv := L.sub_mem (hx h₁) (hx h₂)
  obtain ⟨m,hm⟩ := h _ hv _ hv
  rw [real_inner_self_eq_norm_sq,← dist_eq_norm] at hm
  have hn : 0 ≤ (m:ℝ) := nonneg_of_mul_nonneg_right (hm ▸ sq_nonneg (dist x y)) ha
  have hn' : 0 ≤ m := by exact_mod_cast hn
  exact ⟨m.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg hn',hm]⟩

#print axioms clear_gram
#print axioms IntegralAt.grid
end Sharpness.Packing.Horizon.Crystal
