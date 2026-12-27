import OrbControl

/-! Quantitative geometry near the boundary of an expanding ball. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {ι : Type} {F : Ultrafilter ι} {X₁ Y₁ : ι → Set (Space d)}
variable {u v : ι → Space d} {ρ : ι → ℝ} {e : Space d}
local notation "ν" => (F : Filter ι)

def direction (x : Space d) := ‖x‖⁻¹ • x

theorem direction_norm (hx : 0 < ‖x‖) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']

theorem behind (h : ⟪direction x,y⟫ < -D-1) (hp : 0 < ‖x‖) (hd : D < ‖x‖)
    (hy : ‖y‖^2 < 2*‖x‖) : ‖y+x‖ < ‖x‖-D := by
  have he : ‖x‖*⟪direction x,y⟫ = ⟪y,x⟫ := by
    rw [direction,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul,real_inner_comm]
  apply lt_of_pow_lt_pow_left₀ 2 (sub_nonneg.mpr hd.le)
  rw [norm_add_sq_real]
  linarith only [mul_lt_mul_of_pos_left h hp,he,hy,sq_nonneg D]

theorem direction_limit (hu : Tendsto (fun i => ‖u i‖) ν atTop) :
    ∃ e, ‖e‖ = 1 ∧ Tendsto (fun i => direction (u i)) ν (𝓝 e) := by
  have he : ∀ᶠ i in ν, ‖direction (u i)‖ = 1 :=
    (hu.eventually (eventually_gt_atTop 0)).mono fun _ h => direction_norm h
  obtain ⟨e,_,ht⟩ := bounded_limit (u:=fun i => direction (u i)) (F:=F) (R:=1) (c:=0)
    (he.mono fun i hi => by rw [dist_zero_right,hi])
  exact ⟨e,tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)),ht⟩

theorem eventual_behind (hu : Tendsto (fun i => ‖u i‖) ν atTop)
    (he : Tendsto (fun i => direction (u i)) ν (𝓝 e))
    (hv : Tendsto v ν (𝓝 x)) (h : ⟪e,x⟫ < -D-1) :
    ∀ᶠ i in ν, ‖v i+u i‖ < ‖u i‖-D := by
  have hh := (he.inner (𝕜:=ℝ) hv).eventually (gt_mem_nhds h)
  have hk := (hv.norm.pow 2).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hh,hk,hu.eventually (eventually_gt_atTop D),
    hu.eventually (eventually_gt_atTop (‖x‖^2+1))] with i h₁ h₂ h₃ h₄
  exact behind h₁ (by linarith [sq_nonneg ‖x‖]) h₃ (by linarith [sq_nonneg ‖x‖])

theorem tail_limit (hu : Tendsto (fun i => ‖u i‖) ν atTop)
    (he : Tendsto (fun i => direction (u i)) ν (𝓝 e))
    (hub : ∀ i, ‖u i‖ < ρ i + 1)
    (h : ∀ i, Layers (X₁ i) (Y₁ i) (ρ i) q A W) :
    Tail e (setLimit F fun i => recenter (X₁ i) (u i))
      (setLimit F fun i => recenter (Y₁ i) (u i)) (A+2) W q := by
  rintro k x ⟨v,hv,ht⟩ hx
  have hb := eventual_behind hu he ht (D:=A+W*k+1) (by linarith)
  simp only [dist_comm x]
  refine limit_supported (F:=F) (p:=v) (R:=err q k) (z:=x)
    (A:=fun i => recenter (Y₁ i) (u i)) (u:=fun _ => err q k) ?_ ht tendsto_const_nhds
  filter_upwards [hv,hb] with i h₁ h₂
  obtain ⟨y,hy,hd⟩ := (h i k).1 _ (rec_mem.mp h₁) (by linarith only [hub i,h₂])
  refine ⟨y-u i,rec_sub hy _,?_⟩
  rw [dist_comm,dist_eq_norm,show v i - (y-u i) = v i+u i-y by abel,← dist_eq_norm]
  exact hd

#print axioms tail_limit
end Sharpness.Packing.Horizon
