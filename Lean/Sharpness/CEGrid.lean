import Sharpness.CEContactDensity

/-!
# The even integral hull of an even squared-distance configuration

Polarization of the four squared distances between the endpoints of two
differences gives integral inner products. Bilinearity and the norm
addition law then give an even integral, uniformly separated integer span.
No assumption on rank, periodicity, or containment of the origin is needed.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open scoped RealInnerProductSpace

variable {d : ℕ} {S : Set (Space d)} {x y : Space d}

def differences (S : Set (Space d)) : Set (Space d) :=
  {v | ∃ x ∈ S, ∃ y ∈ S, v = x - y}

def hullZ (S : Set (Space d)) := Submodule.span ℤ (differences S)

theorem sub_mem_hullZ (hx : x ∈ S) (hy : y ∈ S) : x-y ∈ hullZ S :=
  Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

private theorem grid_sub_even (hg : SquaredGrid 2 S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ n : ℕ, ‖x-y‖^2 = 2*n := by
  by_cases h : x = y
  · exact ⟨0,by simp [h]⟩
  · simpa only [dist_eq_norm] using hg hx hy h

theorem differences_integral (hg : SquaredGrid 2 S)
    (hx : x ∈ differences S) (hy : y ∈ differences S) : ∃ n : ℤ, ⟪x,y⟫ = n := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hx
  obtain ⟨w,hw,z,hz,rfl⟩ := hy
  obtain ⟨a,ha⟩ := grid_sub_even hg hu hz
  obtain ⟨b,hb⟩ := grid_sub_even hg hv hw
  obtain ⟨c,hc⟩ := grid_sub_even hg hu hw
  obtain ⟨e,he⟩ := grid_sub_even hg hv hz
  refine ⟨(a : ℤ) + b - c - e,?_⟩
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [norm_sub_sq_real] at ha hb hc he
  push_cast
  linarith only [ha,hb,hc,he]

theorem hullZ_integral (hg : SquaredGrid 2 S)
    (hx : x ∈ hullZ S) (hy : y ∈ hullZ S) : ∃ n : ℤ, ⟪x,y⟫ = n := by
  refine Submodule.span_induction₂ (R := ℤ) (s := differences S) (t := differences S)
    (p := fun u v _ _ => ∃ n : ℤ, ⟪u,v⟫ = n) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · exact fun _ _ hu hv => differences_integral hg hu hv
  · exact fun _ _ => ⟨0,by simp⟩
  · exact fun _ _ => ⟨0,by simp⟩
  · rintro u v w _ _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by rw [inner_add_left,ha,hb,Int.cast_add]⟩
  · rintro u v w _ _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by rw [inner_add_right,ha,hb,Int.cast_add]⟩
  · rintro n u v _ _ ⟨a,ha⟩
    exact ⟨n*a,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,ha,Int.cast_mul]⟩
  · rintro n u v _ _ ⟨a,ha⟩
    exact ⟨n*a,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,ha,Int.cast_mul]⟩

private theorem hullZ_even_int (hg : SquaredGrid 2 S)
    (hx : x ∈ hullZ S) : ∃ n : ℤ, ‖x‖^2 = 2*n := by
  refine Submodule.span_induction (R := ℤ) (s := differences S)
    (p := fun u _ => ∃ n : ℤ, ‖u‖^2 = 2*n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨n,he⟩ := grid_sub_even hg hu hv
    exact ⟨n,by simpa using he⟩
  · exact ⟨0,by simp⟩
  · rintro u v hu hv ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨c,hc⟩ := hullZ_integral hg hu hv
    refine ⟨a+c+b,?_⟩
    rw [norm_add_sq_real,ha,hb,hc]
    push_cast
    ring
  · rintro n u _ ⟨a,ha⟩
    refine ⟨n^2*a,?_⟩
    rw [norm_zsmul ℝ,mul_pow,Real.norm_eq_abs,sq_abs,ha,Int.cast_mul,Int.cast_pow]
    ring

theorem hullZ_even (hg : SquaredGrid 2 S)
    (hx : x ∈ hullZ S) : ∃ n : ℕ, ‖x‖^2 = 2*n := by
  obtain ⟨n,hn⟩ := hullZ_even_int hg hx
  have hp : (0 : ℝ) ≤ n := by linarith [sq_nonneg ‖x‖]
  have hp' : 0 ≤ n := by exact_mod_cast hp
  refine ⟨n.toNat,?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hp', hn]

theorem hullZ_grid (hg : SquaredGrid 2 S) :
    SquaredGrid 2 (hullZ S : Set (Space d)) := by
  intro u hu v hv _
  rw [dist_eq_norm]
  exact hullZ_even hg ((hullZ S).sub_mem hu hv)

theorem hullZ_separated (hg : SquaredGrid 2 S) :
    Separated (Real.sqrt 2) (hullZ S : Set (Space d)) := by
  intro u hu v hv hn
  obtain ⟨n,he⟩ := hullZ_grid hg hu hv hn
  have hpos : 0 < n := by
    by_contra! h
    have hzero := Nat.eq_zero_of_le_zero h
    have hdist := dist_pos.mpr hn
    rw [hzero,Nat.cast_zero,mul_zero] at he
    exact (pow_pos hdist 2).ne' he
  have hle : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  exact Real.sqrt_le_iff.mpr ⟨dist_nonneg,by rw [he]; linarith⟩

theorem hullZ_discrete (hg : SquaredGrid 2 S) : DiscreteTopology (hullZ S) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun u => Metric.isOpen_singleton_iff.mpr ?_
  refine ⟨Real.sqrt 2,by positivity,?_⟩
  intro v hv
  apply Subtype.ext
  by_contra hn
  exact (hullZ_separated hg v.property u.property hn).not_gt hv

#print axioms sub_mem_hullZ
#print axioms differences_integral
#print axioms hullZ_integral
#print axioms hullZ_even
#print axioms hullZ_grid
#print axioms hullZ_separated
#print axioms hullZ_discrete

end Sharpness.Packing
