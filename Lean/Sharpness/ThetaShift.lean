import Sharpness.AsymHalf
import Sharpness.ThetaCountsBase

/-!
# Poisson summation on four-coordinate blocks

Each selected block is shifted by 1/2 in all four coordinates. Its
squared norm is integral and its dual phase is the sign of the sum of
the corresponding integer coordinates. Both series are indexed by
the squared Euclidean norm with no change of scale.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open MeasureTheory Module ZSpan
open scoped RealInnerProductSpace Real
noncomputable section
namespace Sharpness.ThetaShift
open ThetaFour Packing Packing.Asym

variable {d h : ℕ}

abbrev Blocks (h : ℕ) := Fin h → Z4
abbrev shell (s : Fin h → Bool) := weight s
abbrev signs (s : Fin h → Bool) := ThetaFour.sign s

private def std (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
private abbrev grid (d : ℕ) := Submodule.span ℤ (Set.range (std d).toBasis)

private theorem coordinates (z : grid d) :
    ∃ n : Fin d → ℤ, ∀ i, (z : Space d) i = (n i : ℝ) := by
  choose a ha using ((std d).toBasis.mem_span_iff_repr_mem ℤ (z:Space d)).mp z.property
  refine ⟨a,fun i => ?_⟩
  simpa [std] using (ha i).symm

private theorem integral (d : ℕ) : IntegralHull (grid d) := by
  intro x hx y hy
  obtain ⟨u,hu⟩ := coordinates (d:=d) ⟨x,hx⟩
  obtain ⟨v,hv⟩ := coordinates (d:=d) ⟨y,hy⟩
  refine ⟨∑ j, u j * v j,?_⟩
  rw [PiLp.inner_apply,Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply,hu,hv,Int.cast_mul]

private theorem covol (d : ℕ) : ZLattice.covolume (grid d) volume = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (grid d) volume
    (ZSpan.isAddFundamentalDomain (std d).toBasis volume)]
  rw [measureReal_congr (fundamentalDomain_ae_parallelepiped (std d).toBasis volume),
    measureReal_def, (std d).coe_toBasis, (std d).volume_parallelepiped, ENNReal.toReal_one]

private def axis (h : ℕ) : Fin h × Fin 4 ≃ Fin (4*h) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

private def point (x : Blocks h) : grid (4*h) := by
  let v : Fin (4*h) → ℤ := fun k => x ((axis h).symm k).1 ((axis h).symm k).2
  refine ⟨WithLp.toLp 2 (fun k => (v k:ℝ)),?_⟩
  apply ((std (4*h)).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro k
  exact ⟨v k,by simp [std]⟩

private theorem point_apply (x : Blocks h) (i : Fin h) (j : Fin 4) :
    (point x : Space (4*h)) (axis h (i,j)) = (x i j:ℝ) := by
  simp [point]

private def latticeEquiv (h : ℕ) : Blocks h ≃ grid (4*h) := by
  refine Equiv.ofBijective point ⟨?_,?_⟩
  · intro x y hxy
    funext i j
    have h := congrArg (fun z : grid (4*h) => (z:Space (4*h)) (axis h (i,j))) hxy
    simpa only [point_apply,Int.cast_inj] using h
  · intro z
    obtain ⟨v,hv⟩ := coordinates z
    refine ⟨fun i j => v (axis h (i,j)),?_⟩
    apply Subtype.ext
    ext k
    obtain ⟨⟨i,j⟩,rfl⟩ := (axis h).surjective k
    rw [point_apply,hv]

private def shift (s : Fin h → Bool) : Space (4*h) :=
  WithLp.toLp 2 fun k => if s ((axis h).symm k).1 then (1/2:ℝ) else 0

private theorem shift_apply (s : Fin h → Bool) (i : Fin h) (j : Fin 4) :
    shift s (axis h (i,j)) = if s i then 1/2 else 0 := by simp [shift]

theorem block_norm (b : Bool) (x : Z4) :
    (∑ j, ((x j:ℝ) + if b then 1/2 else 0)^2) = (blockWeight b x:ℝ) := by
  cases b
  · have h : (blockWeight false x:ℝ) = (ThetaFour.sq x:ℝ) := by
      exact_mod_cast blockWeight_false x
    simp [h,ThetaFour.sq]
  · have h : 4*(blockWeight true x:ℝ) = (ThetaFour.sq (doubleShift x):ℝ) := by
      exact_mod_cast blockWeight_true x
    apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
    rw [h,Finset.mul_sum,ThetaFour.sq,Int.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [doubleShift,Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      Int.cast_one,ite_true]
    ring

private theorem shifted_norm (s : Fin h → Bool) (x : Blocks h) :
    ‖(latticeEquiv h x : Space (4*h)) + shift s‖^2 = (weight s x:ℝ) := by
  change ‖(point x : Space (4*h)) + shift s‖^2 = _
  rw [EuclideanSpace.norm_sq_eq,← (axis h).sum_comp,Fintype.sum_prod_type,
    weight,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.add_apply,point_apply,shift_apply,Real.norm_eq_abs,sq_abs]
  exact block_norm _ _

private theorem unshifted_norm (x : Blocks h) :
    ‖(latticeEquiv h x : Space (4*h))‖^2 = (weight (fun _ => false) x:ℝ) := by
  have hz : shift (fun _ : Fin h => false) = 0 := by ext k; simp [shift]
  simpa only [hz,add_zero] using shifted_norm (fun _ => false) x

private theorem phase_sum (a : Fin h → ℤ) (s : Finset (Fin h)) :
    (-1:ℝ) ^ (∑ i ∈ s, a i) = ∏ i ∈ s, (-1:ℝ) ^ a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),ih]

private theorem shifted_frequency (s : Fin h → Bool) (x : Blocks h) :
    frequency (grid (4*h)) 1 (shift s) (latticeEquiv h x) = ThetaFour.sign s x := by
  let a (i : Fin h) : ℤ := if s i then ∑ j, x i j else 0
  have ht : 2*π*⟪(point x : Space (4*h)),shift s⟫ = ((∑ i, a i : ℤ):ℝ)*π := by
    rw [PiLp.inner_apply,← (axis h).sum_comp,Fintype.sum_prod_type,Int.cast_sum,
      Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s i
    · simp only [a,h,ite_true,Real.inner_apply,point_apply,shift_apply,Int.cast_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    · simp [a,h,point_apply,shift_apply]
  change frequency _ _ _ (point x) = _
  rw [frequency, one_pow,inv_one,one_mul,ht, Real.cos_int_mul_pi,phase_sum,ThetaFour.sign]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : s i <;> simp [a,h,blockSign]

/-- Relabel shell indices by an equivalence of the underlying point sets. -/
theorem mass_reindex {ι κ : Type*} (e : ι ≃ κ) (m : κ → ℕ) (w : κ → ℝ) :
    Asym.mass (m ∘ e) (w ∘ e) = Asym.mass m w := by
  funext n
  let φ : (m ∘ e) ⁻¹' {n} ≃ m ⁻¹' {n} := e.subtypeEquiv (fun _ => Iff.rfl)
  exact φ.tsum_eq (fun j => w j)

/-- A selected four-coordinate half-translate on the physical side
corresponds to the parity character on the undilated frequency lattice. -/
theorem shifted (s : Fin h → Bool) {e : Space (4*h)} (he : ‖e‖ = 1) :
    Formula (Asym.mass (weight s) (fun _ => 1)) (Asym.mass (weight (fun _ => false)) (ThetaFour.sign s))
      (integerShell e) (integerShell e) := by
  let E := latticeEquiv h
  let m := weight s ∘ E.symm
  let n := weight (fun _ => false) ∘ E.symm
  have hm (z : grid (4*h)) : ‖(1:ℝ) • ((z:Space (4*h))+shift s)‖^2 =
      ‖integerShell e (m z)‖^2 := by
    obtain ⟨x,rfl⟩ := E.surjective z
    rw [one_smul,integerShell_norm he]
    simpa only [m,Function.comp_apply,E.symm_apply_apply] using shifted_norm s x
  have hn (z : grid (4*h)) : ‖(1:ℝ)⁻¹ • (z:Space (4*h))‖^2 =
      ‖integerShell e (n z)‖^2 := by
    obtain ⟨x,rfl⟩ := E.surjective z
    rw [inv_one,one_smul,integerShell_norm he]
    simpa only [n,Function.comp_apply,E.symm_apply_apply] using unshifted_norm x
  have ht := shifted_formula _ (integral _) (covol _) (shift s) one_pos m n hm hn
  rw [← mass_reindex E m, ← mass_reindex E n] at ht
  have hm' : m ∘ E = weight s := funext fun x => by simp [m]
  have hn' : n ∘ E = weight (fun _ => false) := funext fun x => by simp [n]
  have hf : frequency _ 1 (shift s) ∘ E = ThetaFour.sign s := funext (shifted_frequency s)
  rw [hm',hn',hf] at ht
  exact ht

/-- One four-dimensional block, with the full complex character rather
than only its real part. This also serves for complex Gaussians. -/
theorem one_lattice :
    ∃ (L : Submodule ℤ (Space 4)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (E : Z4 ≃ L) (v : Space 4), IntegralHull L ∧ ZLattice.covolume L volume = 1 ∧
      ∀ x : Z4, ‖(E x : Space 4)‖^2 = (blockWeight false x:ℝ) ∧
        ‖(E x : Space 4)+v‖^2 = (blockWeight true x:ℝ) ∧
        Packing.phase (-(E x : Space 4)) v = (blockSign true x : ℂ) := by
  let f : Z4 ≃ Blocks 1 :=
    ⟨fun x _ => x, fun y => y 0, fun _ => rfl,
      fun y => funext fun i => congrArg y (Subsingleton.elim _ _)⟩
  let v := shift (fun _ : Fin 1 => true)
  refine ⟨grid 4, inferInstance, inferInstance, f.trans (latticeEquiv 1), v,
    integral 4,covol 4,?_⟩
  intro x
  refine ⟨?_,?_,?_⟩
  · simpa [weight,f] using unshifted_norm (f x)
  · simpa [weight,f,v] using shifted_norm (fun _ => true) (f x)
  · have ht : 2*π*⟪(point (f x):Space (4*1)), v⟫ = ((∑ i, x i : ℤ):ℝ)*π := by
      rw [PiLp.inner_apply,← (axis 1).sum_comp,Fintype.sum_prod_type,Fin.sum_univ_one,
        Int.cast_sum, Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v, Real.inner_apply, point_apply, shift_apply, ite_true]
      change 2*π*((x i:ℝ)*(1/2)) = (x i:ℝ)*π
      ring
    change Packing.phase (-(point (f x):Space (4*1))) v = _
    rw [Packing.phase,inner_neg_left,neg_mul,neg_mul_neg,ht,
      Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc,
      Complex.exp_intCast_mul,Complex.exp_pi_mul_I]
    simp [blockSign]

#print axioms one_lattice
#print axioms block_norm
#print axioms mass_reindex
#print axioms shifted
end Sharpness.ThetaShift
