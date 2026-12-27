import BlkPlanks

/-! Finite inner and outer line lengths realize any rate below the strict limiting rate. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


variable {Z : ℝ → Prop} {σ s J : ℝ}

structure Budget (Z : ℝ → Prop) (s σ k ε L J : ℝ) : Prop where
  pos : 0 < s
  speed : 0 < σ
  slack : σ < 2
  scale : 0 < k
  bonus : 0 < ε
  outer : 0 < L
  inner : 0 < J
  nested : J ≤ L
  weight : (2*π)^2*s*L ≤ k*σ^2*J
  cover : ∀ {w f g h F : ℝ → ℝ}, Jet w f g h → Rise F (-L) L → 0 ≤ F (-L) →
    (∀ t ∈ Set.Icc (-L) L, Z (F t) → Pin w f t) →
      k * energy g (-J) J + ε * energy w (-J) J ≤ energy h (-L) L

def Rate (Z : ℝ → Prop) (s : ℝ) := ∃ σ k ε L J, Budget Z s σ k ε L J

theorem choose_speed (hs : 0 < s) (hk : π^2*s < k) :
    ∃ σ, 0 < σ ∧ σ < 2 ∧ (2*π)^2*s < k*σ^2 := by
  have hp : 0 < k := (show 0 < π^2*s by positivity).trans hk
  let x := (2*π)^2*s / k
  have hx : 0 < x := by unfold x; positivity
  have hl : x < 2^2 := (div_lt_iff₀ hp).mpr (by linarith only [hk])
  have hr := Real.sq_sqrt hx.le
  have he : Real.sqrt x < 2 := by nlinarith
  obtain ⟨σ,hσ,h₂⟩ := exists_between he
  refine ⟨σ,(Real.sqrt_pos.2 hx).trans hσ,h₂,?_⟩
  rw [mul_comm k,← div_lt_iff₀ hp]
  exact hr.symm.trans_lt (pow_lt_pow_left₀ hσ (Real.sqrt_nonneg _) (by decide))

theorem choose_width (hR : 0 < R) (ha : 0 < a) (hab : a < b) :
    ∃ J, 0 < J ∧ a*(J+R) ≤ b*J := by
  have hp := sub_pos.mpr hab
  refine ⟨a*R/(b-a),by positivity,?_⟩
  linarith only [div_mul_cancel₀ (a*R) hp.ne']

theorem available (p : Blocks Z A D) :
    ∃ B, 4/A^2 ≤ B ∧ (D < A → 4/A^2 < B) ∧ ∀ s, 0 < s → s < B → Rate Z s := by
  obtain ⟨H,ρ,hH,hu⟩ := planks_of_blocks p
  obtain ⟨K,h₁,h₂,h₃⟩ := gain hH p.pos p.gap
  have he : (freq A)^2 = 4/A^2 * π^2 := by unfold freq;rw [div_pow];ring
  have hπ : 0 < π^2 := by positivity
  refine ⟨K/π^2,(le_div_iff₀ hπ).mpr (he ▸ h₁),
    fun h => (lt_div_iff₀ hπ).mpr (he ▸ h₂ h),?_⟩
  intro s hs hsk
  obtain ⟨k,hk,hk'⟩ := exists_between (show π^2*s < K by
    rw [mul_comm];exact (lt_div_iff₀ hπ).mp hsk)
  obtain ⟨ε,hε,hc⟩ := h₃ _ hk'
  obtain ⟨σ,hσ,h₂',hw⟩ := choose_speed hs hk
  obtain ⟨J,hJ,hj⟩ := choose_width (hu.mesh.first.trans_le (le_max_left (ρ 0) H))
    (by positivity) hw
  have hR := hu.mesh.first.trans_le (le_max_left (ρ 0) H)
  have hp := (mul_pos hπ hs).trans hk
  refine ⟨σ,k,ε,J+max (ρ 0) H,J,hs,hσ,h₂',hp,hε,by positivity,hJ,
    le_add_of_nonneg_right hR.le,hj,?_⟩
  intro w f g h F hw hr hF hz
  exact hu.cover hw hc hp.le hε.le hr hF hz (by linarith) (by linarith) le_rfl


#print axioms choose_speed
#print axioms choose_width
#print axioms available
end Sharpness.Packing.Clamp
