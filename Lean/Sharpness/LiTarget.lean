import Sharpness.LiDiscrete

/-!
# The finite dual targets for dimensions three and four

The all-packing upper inequalities are independent inputs. The two-translate
witness illustrates a nonzero bound in dimension four and misses the target.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped Real
noncomputable section
namespace Sharpness.Packing.Li

def Target (d m q : ℕ) (b : ℝ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → Fin d → ℤ) (w : Fin n → ℝ) (a : Fin n),
    Certificate m q x w a ∧ b < (∑ i, w i) / (m:ℝ)^d

theorem target_lower {d m q : ℕ} {b : ℝ} (h : Target d m q b) :
    b < LP d 2 := by
  obtain ⟨_,_,_,_,c,hb⟩ := h
  exact hb.trans_le (finite_lower c)

theorem low_inputs (d : ℕ)
    (h₃ : d = 3 → Target 3 53 89 (18398089 / 10^8))
    (h₄ : d = 4 → Target 4 30 66 (12914461 / 10^8))
    (u₃ : d = 3 → LowRanks.ballVolume 3 * (density 3 2).toReal ≤ 770271 / 10^6)
    (u₄ : d = 4 → LowRanks.ballVolume 4 * (density 4 2).toReal ≤ 636108 / 10^6) :
    LowInputs d 2 := by
  constructor
  · rintro rfl
    simpa using And.intro (target_lower (h₃ rfl)) (u₃ rfl)
  · rintro rfl
    simpa using And.intro (target_lower (h₄ rfl)) (u₄ rfl)

def body (i : Fin 2) : Fin 4 → ℤ := fun _ => i.val

private theorem angle_zero (k : Fin 4 → Fin 2) : angle 2 k (body 0) = 0 := by
  simp [angle,body]

theorem body_valid : Certificate 2 4 body (fun _ => 1) 0 := by
  refine ⟨by decide, by decide, rfl, ?_, fun _ => zero_le_one, ?_, ?_, ?_⟩
  · have hs : Real.sqrt (↑(4:ℕ) : ℝ) = 2 := by
      norm_num
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num),Real.sqrt_nonneg (4:ℝ)]
    rw [hs]
    norm_num
  · intro i j
    simp [body]
    omega
  · intro i hi
    have he : i = 1 := by omega
    simp [he,body]
  · intro k
    rw [Fin.sum_univ_two,angle_zero,Real.cos_zero,one_mul,one_mul]
    linarith only [Real.neg_one_le_cos (angle 2 k (body 1))]

theorem body_target : Target 4 2 4 (1/9) := by
  exact ⟨2, body, fun _ => 1, 0, body_valid, by norm_num [Fin.sum_univ_two]⟩

theorem body_lower : 1 / 8 ≤ LP 4 2 := by
  have h := finite_lower body_valid
  norm_num [Fin.sum_univ_two] at h
  exact h

theorem body_rejects :
    ¬ Certificate 2 4 body (fun i => if i = 0 then 1 else 2) 0 := by
  intro h
  let k : Fin 4 → Fin 2 := fun j => if j = 0 then 1 else 0
  have ha : angle 2 k (body 1) = π := by
    unfold angle
    rw [Finset.sum_eq_single (0:Fin 4)]
    · norm_num [k,body]
    · intro j _ hj
      simp [k,hj]
    · simp
  have ht := h.dual k
  rw [Fin.sum_univ_two,angle_zero,ha,Real.cos_zero,Real.cos_pi] at ht
  norm_num at ht

#print axioms target_lower
#print axioms low_inputs
#print axioms body_valid
#print axioms body_target
#print axioms body_lower
#print axioms body_rejects
end Sharpness.Packing.Li
