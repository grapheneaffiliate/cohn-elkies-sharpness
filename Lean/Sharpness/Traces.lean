import Sharpness.Equality

/-!
# Clamped traces in the original radial variable

Sequences are indexed by squared radii. The value and derivative refer
directly to the restrictions along a unit ray, before analytic extension.
Discarding an arbitrary initial segment has no cost.
-/

set_option autoImplicit false
open Real MeasureTheory
open scoped FourierTransform

namespace Sharpness

theorem Mesh.positive {u : ℕ → ℝ} {A : ℝ} (h : Mesh u A) (i : ℕ) :
    0 < u i := h.first.trans_le (h.strict.monotone (Nat.zero_le _))

theorem mesh_tail {u : ℕ → ℝ} {A : ℝ} (hu : StrictMono u)
    (hun : ∀ x : ℝ, ∃ n, x ≤ u n) {N : ℕ} (hpos : 0 < u N)
    (hstep : ∀ i ≥ N, u (i+1) ≤ u i + A) : Mesh (fun i => u (N + i)) A := by
  refine ⟨by simpa, fun _ _ h => hu (Nat.add_lt_add_left h N), ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := hun x
    exact ⟨n, hn.trans (hu.monotone (Nat.le_add_left _ _))⟩
  · intro i
    simpa [Nat.add_assoc] using hstep (N + i) (Nat.le_add_right _ _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {f : V → ℂ} {e : V}

def ClampedAt (f : V → ℂ) (e : V) (t : ℝ) : Prop :=
  f (Real.sqrt t • e) = 0 ∧ HasDerivAt (fun r : ℝ => f (r • e)) 0 (Real.sqrt t)

theorem IsProfile.double_zero {F : ℂ → ℂ} (h : IsProfile f F)
    (hd : Differentiable ℂ F) (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t)
    (hz : ClampedAt f e t) : F t = 0 ∧ deriv F t = 0 := by
  refine ⟨(h.at_radius he ht.le).trans hz.1, ?_⟩
  have hline : (fun r : ℝ => f (r • e)) =
      F ∘ (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ)) := by
    funext r
    rw [← h _, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    rfl
  have hsq : HasDerivAt (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ))
      ((2 * Real.sqrt t : ℝ) : ℂ) (Real.sqrt t) := by
    simpa using ((hasDerivAt_id' (Real.sqrt t)).pow 2).ofReal_comp
  have hz' := hz.2
  rw [hline] at hz'
  have heq := ((hd _).hasDerivAt.comp _ hsq).unique hz'
  simp only [Real.sq_sqrt ht.le] at heq
  exact (mul_eq_zero.mp heq).resolve_right
    (Complex.ofReal_ne_zero.mpr (by positivity))

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem radial_clamped {k l A B : ℝ} {u v : ℕ → ℝ} (h : FourierData f e k l)
    (hn : ∃ x, f x ≠ 0) (ha : 0 < A) (hb : 0 < B) (mu : Mesh u A) (mv : Mesh v B)
    (hf : ∀ i, ClampedAt f e (u i)) (hj : ∀ i, ClampedAt (𝓕 f) e (v i)) :
    4 < A * B := by
  have p := h.profiles
  exact radial_mesh h hn ha hb mu mv
    (fun i => p.left.double_zero p.entireF h.unit (mu.positive i) (hf i))
    (fun i => p.right.double_zero p.entireJ h.unit (mv.positive i) (hj i))

end Sharpness

#print axioms Sharpness.mesh_tail
#print axioms Sharpness.IsProfile.double_zero
#print axioms Sharpness.radial_clamped
