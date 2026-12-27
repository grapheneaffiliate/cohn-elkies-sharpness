import Sharpness.ThetaFinite

/-! Dimension 32. Explicit change of basis and two-sided correction checks. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Sharpness.Packing.Asym.D32
open ThetaParity

def p (i : ℕ) : ℝ :=
  ([1,4,25/4,19/4,4,19/4,25/4,4,1] : List ℝ)[i]?.getD 0

def w (i : ℕ) : ℝ :=
  ([68295061205356303104,273180244821425212416,426844132533476894400,
    324401540725442439744,273180244821425191296,324401540725442440960,
    426844132533476896000,273180244821425213440,68295061205356303360] : List ℝ)[i]?.getD 0

theorem symm : ∀ i ≤ 8, p (8-i) = p i := by
  intro i hi
  interval_cases i <;> rfl

theorem p_uv (i : ℕ) (hi : i ≤ 8) :
    toUV 8 p i = ([1,0,-3,0,39,0,183,0,36] : List ℝ)[i]?.getD 0 := by
  interval_cases i <;> norm_num [toUV,Finset.sum_range_succ,Nat.choose,p]

theorem parity : ∀ i ≤ 8, i%2 = 1 → toUV 8 p i = 0 := by
  intro i hi ho
  rw [p_uv i hi]
  interval_cases i <;> first | rfl | omega

theorem left_uv (i : ℕ) (hi : i ≤ 8) :
    uvCorrection 8 w (toUV 8 p) 68295061205356303104 i =
      ([0,0,0,0,-337920,1390592,-2041856,1394688,-339968] : List ℝ)[i]?.getD 0 := by
  rw [uvCorrection,p_uv i hi]
  interval_cases i <;> norm_num [toUV,Finset.sum_range_succ,Nat.choose,w]

theorem right_uv (i : ℕ) (hi : i ≤ 8) :
    uvCorrection 8 (reverseRow 8 w) (toUV 8 p) 68295061205356303360 i =
      ([0,0,0,0,-354304,1378304,-2111488,1374208,-352256] : List ℝ)[i]?.getD 0 := by
  rw [uvCorrection,p_uv i hi]
  interval_cases i <;> norm_num [toUV,reverseRow,Finset.sum_range_succ,Nat.choose,w]

theorem left : Correction 2 8 (E 4)
    (uvCorrection 8 w (toUV 8 p) 68295061205356303104)
    2 (960^4) 68295061205356303104 18907 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro i hi hl
    rw [left_uv i hi]
    interval_cases i <;> rfl
  · intro i hi ho
    rw [left_uv i hi]
    interval_cases i <;> first | omega | norm_num
  · intro i hi he
    rw [left_uv i hi]
    interval_cases i <;> first | omega | norm_num [E,Nat.even_iff,Nat.choose]

theorem right : Correction 2 8 (E 4)
    (uvCorrection 8 (reverseRow 8 w) (toUV 8 p) 68295061205356303360)
    2 (960^4) 68295061205356303360 19551 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · intro i hi hl
    rw [right_uv i hi]
    interval_cases i <;> rfl
  · intro i hi ho
    rw [right_uv i hi]
    interval_cases i <;> first | omega | norm_num
  · intro i hi he
    rw [right_uv i hi]
    interval_cases i <;> first | omega | norm_num [E,Nat.even_iff,Nat.choose]

#print axioms symm
#print axioms p_uv
#print axioms parity
#print axioms left_uv
#print axioms right_uv
#print axioms left
#print axioms right
end Sharpness.Packing.Asym.D32
