import Sharpness.LiAnalytic

/-!
# The finite cosine inequalities for Li's discrete dual program

Each entry represents a single point of the integer cube. Repeated entries
are allowed outside the origin. The inequalities use only integer positions,
a real array of nonnegative weights, and frequencies in a finite cube.
-/
open MeasureTheory Module ZSpan
open scoped SchwartzMap FourierTransform RealInnerProductSpace Real
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Sharpness.Packing.Li
open HalfMass

variable {d m q : ℕ} {α : Type} [Fintype α]

/-- The Euclidean phase at a finite frequency. -/
def angle (m : ℕ) (k : Fin d → Fin m) (x : Fin d → ℤ) : ℝ :=
  2 * π * (∑ j, (k j).val * (x j : ℝ)) / m

structure Certificate (m q : ℕ) (x : α → Fin d → ℤ) (w : α → ℝ) (a : α) : Prop where
  positive : 0 < q
  size : q ≤ m^2
  origin : x a = 0
  mass : w a = (Real.sqrt q / 2)^d
  weights : ∀ i, 0 ≤ w i
  centered : ∀ i j, 2*|x i j| ≤ (m:ℤ)
  radius : ∀ i, i ≠ a → (q : ℤ) ≤ ∑ j, (x i j)^2
  dual : ∀ k : Fin d → Fin m, 0 ≤ ∑ i, w i * Real.cos (angle m k (x i))

private def e (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
private abbrev grid (d : ℕ) := Submodule.span ℤ (Set.range (e d).toBasis)

private theorem coord (z : grid d) : ∃ n : Fin d → ℤ, ∀ i, (z : Space d) i = (n i : ℝ) := by
  choose a ha using ((e d).toBasis.mem_span_iff_repr_mem ℤ (z:Space d)).mp z.property
  refine ⟨a,fun i => ?_⟩
  simpa [e] using (ha i).symm

private theorem integral_grid (d : ℕ) : IntegralHull (grid d) := by
  intro x hx y hy
  obtain ⟨u,hu⟩ := coord (d:=d) ⟨x,hx⟩
  obtain ⟨v,hv⟩ := coord (d:=d) ⟨y,hy⟩
  refine ⟨∑ j, u j * v j,?_⟩
  rw [PiLp.inner_apply,Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply,hu,hv,Int.cast_mul]

private theorem covol_grid (d : ℕ) : ZLattice.covolume (grid d) volume = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (grid d) volume
    (ZSpan.isAddFundamentalDomain (e d).toBasis volume)]
  rw [measureReal_congr (fundamentalDomain_ae_parallelepiped (e d).toBasis volume),
      measureReal_def, (e d).coe_toBasis, (e d).volume_parallelepiped, ENNReal.toReal_one]

private def shift (m : ℕ) (x : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => (x i : ℝ) / m)

private theorem centered_square (x n : ℤ) (hx : 2*|x| ≤ (m:ℤ)) :
    x^2 ≤ ((m:ℤ)*n+x)^2 := by
  by_cases h : n = 0
  · simp [h]
  rw [sq_le_sq]
  have hn : 1 ≤ |n| := by have := abs_pos.mpr h; omega
  have hmul := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg m)
  rw [mul_one] at hmul
  have h₂ : (m:ℤ) ≤ |(m:ℤ)*n| := by rwa [abs_mul,abs_of_nonneg (Int.natCast_nonneg m)]
  have h₁ : |(m:ℤ)*n| ≤ |(m:ℤ)*n+x| + |x| := by
    simpa using abs_add_le ((m:ℤ)*n+x) (-x)
  linarith only [hx,h₁,h₂]

private theorem shifted_norm (hm : 0 < m) (x : Fin d → ℤ) (z : grid d)
    (n : Fin d → ℤ) (hn : ∀ j, (z:Space d) j = (n j : ℝ))
    (hq : (q : ℤ) ≤ ∑ j, ((m:ℤ)*n j+x j)^2) :
    Real.sqrt q / m ≤ ‖(z:Space d) + shift m x‖ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have H : (q:ℝ) ≤ ∑ j, ((m:ℝ)*(n j:ℝ)+(x j:ℝ))^2 := by exact_mod_cast hq
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg q),EuclideanSpace.norm_sq_eq]
  refine (div_le_div_of_nonneg_right H (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs,sq_abs,PiLp.add_apply,hn]
  change _ = ((n j : ℝ) + x j / (m:ℝ)) ^ 2
  field_simp

private theorem support {x : α → Fin d → ℤ} {w : α → ℝ} {a : α}
    (h : Certificate m q x w a) (hm : 0 < m) (i : α) (z : grid d) (hi : i ≠ a ∨ z ≠ 0) :
    Real.sqrt q / m ≤ ‖(z:Space d) + shift m (x i)‖ := by
  obtain ⟨n,hn⟩ := coord z
  apply shifted_norm hm (x i) z n hn
  by_cases ha : i = a
  · subst i
    have hz := hi.resolve_left (not_not.mpr rfl)
    have hnz : ∃ j, n j ≠ 0 := by
      by_contra! hzero
      apply hz
      ext j
      simp [hn,hzero]
    obtain ⟨j,hj⟩ := hnz
    rw [h.origin]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k => ((m:ℤ)*n k+(0 : Fin d → ℤ) k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j))
    rw [Pi.zero_apply,add_zero,mul_pow]
    have hh : (q:ℤ) ≤ (m:ℤ)^2 := by exact_mod_cast h.size
    have hpos : 1 ≤ (n j)^2 := by
      have hs : 0 < (n j)^2 := sq_pos_of_ne_zero hj
      omega
    exact hh.trans (le_mul_of_one_le_right (sq_nonneg _) hpos)
  · exact (h.radius _ ha).trans (Finset.sum_le_sum fun j _ =>
      centered_square (x i j) (n j) (h.centered i j))

private theorem reduce_angle (hm : 0 < m) (z : grid d) :
    ∃ k : Fin d → Fin m, ∀ x : Fin d → ℤ,
      Real.cos (2*π*⟪(z:Space d),shift m x⟫) = Real.cos (angle m k x) := by
  obtain ⟨n,hn⟩ := coord z
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hm'' : (0:ℝ) < m := by exact_mod_cast hm
  let k : Fin d → Fin m := fun i => ⟨(n i % (m:ℤ)).toNat,by
    have h := Int.emod_lt_of_pos (n i) hm'
    omega⟩
  let t : Fin d → ℤ := fun i => n i / (m:ℤ)
  have hnt (i : Fin d) : (n i:ℝ) = (k i).val + (m:ℝ) * (t i:ℝ) := by
    have he : n i = ((k i).val:ℤ) + (m:ℤ)*t i := by
      dsimp [k,t]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne'),Int.emod_add_mul_ediv]
    exact_mod_cast he
  refine ⟨k,fun x => ?_⟩
  rw [← Real.cos_add_int_mul_two_pi (angle m k x) (∑ j, t j * x j)]
  congr 1
  rw [PiLp.inner_apply,angle,Int.cast_sum,Finset.mul_sum,Finset.mul_sum,
    Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply,hn,hnt,Int.cast_mul]
  simp only [shift, WithLp.ofLp_toLp]
  field_simp

theorem finite_lower {x : α → Fin d → ℤ} {w : α → ℝ} {a : α}
    (h : Certificate m q x w a) :
    (∑ i, w i) / (m:ℝ)^d ≤ LP d 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by
    have hq := h.positive.trans_le h.size
    rw [hz] at hq
    norm_num at hq
  have hq : (0:ℝ) < q := by exact_mod_cast h.positive
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : 0 < Real.sqrt q / m := by positivity
  have hfreq : ∀ z : grid d, 0 ≤ ∑ i,
      w i * Real.cos (2*π*⟪(z:Space d),shift m (x i)⟫) := by
    intro z
    obtain ⟨k,hk⟩ := reduce_angle hm z
    simp_rw [hk]
    exact h.dual k
  have hbound := shifted_bound (grid d) (integral_grid d) (covol_grid d)
    (fun i => shift m (x i)) w a hr (by ext; simp [h.origin,shift]) h.weights
    (by rw [h.mass]; positivity) (support h hm) hfreq
  rw [lp_scale d _ _ hr (by norm_num : (0:ℝ) < 2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ (Real.sqrt q / m / 2)^d))
  rw [h.mass,show Real.sqrt q / m / 2 = Real.sqrt q / 2 / m by ring,div_pow]
  field_simp

#print axioms finite_lower

end Sharpness.Packing.Li
