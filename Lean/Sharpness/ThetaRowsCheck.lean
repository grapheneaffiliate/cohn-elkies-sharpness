import Sharpness.ThetaTable

/-! Integer certificates for the change of basis and the two corrections. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Sharpness.Packing.Asym.FiniteWeights
open Tables ThetaParity

def scaled (p : Row) (D : ℕ) (i : ℕ) := (el p i : ℝ)/D

def mapZ (h : ℕ) (w : ℕ → ℤ) (j : ℕ) : ℤ :=
  partialSum (fun i => w i * 2^i * (-1)^(j-i) * ((h-i).choose (j-i) : ℤ)) (j+1)

theorem mapZ_cast (h : ℕ) (w : ℕ → ℤ) (j : ℕ) :
    (mapZ h w j : ℝ) = toUV h (fun i => (w i:ℝ)) j := by
  rw [← toUVZ_cast,mapZ,toUVZ,partialSum_eq]

theorem map_scaled (h D : ℕ) (p : Row) (j : ℕ) :
    toUV h (scaled p D) j = (mapZ h (el p) j : ℝ)/D := by
  rw [mapZ_cast]
  unfold toUV scaled
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

def rev (h : ℕ) (w : Row) (j : ℕ) := el w (h-j)

def baseOk (h : ℕ) (p : Row) : Bool :=
  check h p (rev h p) &&
  (List.range (h+1)).all fun i => decide (i%2=1 → mapZ h (el p) i = 0)

theorem symmetric {h : ℕ} {p : Row} (D : ℕ) (hc : baseOk h p = true) (i : ℕ) (hi : i ≤ h) :
    scaled p D (h-i) = scaled p D i := by
  have he : el p i = el p (h-i) := checked ((show check h p (rev h p) = true ∧ ((List.range (h+1)).all fun i => decide (i%2=1 → mapZ h (el p) i = 0)) = true from by simpa only [baseOk,Bool.and_eq_true] using hc)).1 i hi
  rw [scaled,scaled,he]

theorem odd_zero {h : ℕ} {p : Row} (D : ℕ) (hc : baseOk h p = true) (i : ℕ)
    (hi : i ≤ h) (ho : i%2=1) : toUV h (scaled p D) i = 0 := by
  have hz : i%2=1 → mapZ h (el p) i = 0 := of_decide_eq_true
    (List.all_eq_true.mp ((show check h p (rev h p) = true ∧ ((List.range (h+1)).all fun i => decide (i%2=1 → mapZ h (el p) i = 0)) = true from by simpa only [baseOk,Bool.and_eq_true] using hc)).2 i (List.mem_range.mpr (by omega)))
  rw [map_scaled,hz ho,Int.cast_zero,zero_div]

def corr (h : ℕ) (w : ℕ → ℤ) (p : Row) (L i : ℕ) :=
  mapZ h w i - (L:ℤ)*mapZ h (el p) i

theorem corr_eq {D : ℕ} (hD : 0 < D) (h : ℕ) (w : ℕ → ℤ) (p : Row) (L i : ℕ) :
    uvCorrection h (fun j => (w j:ℝ)) (toUV h (scaled p D)) ((L:ℝ)*D) i =
      (corr h w p L i : ℝ) := by
  rw [uvCorrection,map_scaled,← mapZ_cast,corr,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  field_simp

def corrOk (m n : ℕ) (w : ℕ → ℤ) (p : Row) (L H : ℕ) : Bool :=
  (List.range (2*n+1)).all fun i =>
    let x := corr (2*n) w p L i
    decide ((i < 2*m → x=0) ∧ (i%2=1 → 0≤x) ∧
      (i%2=0 → 0≤x + (H:ℤ)*((n.choose (i/2):ℤ)*3^(i/2))))

theorem checked_correction {m n D L H : ℕ} {p : Row} {w : ℕ → ℤ} {c : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hb : (H:ℝ)*960^n < ((L:ℝ)*D)*c)
    (hc : corrOk m n w p L H = true) :
    Correction m (2*n) (E n)
      (uvCorrection (2*n) (fun j => (w j:ℝ)) (toUV (2*n) (scaled p D)) ((L:ℝ)*D))
      c (960^n) ((L:ℝ)*D) H := by
  have h (i : ℕ) (hi : i ≤ 2*n) :
      (i < 2*m → corr (2*n) w p L i = 0) ∧ (i%2=1 → 0 ≤ corr (2*n) w p L i) ∧
      (i%2=0 → 0 ≤ corr (2*n) w p L i + (H:ℤ)*((n.choose (i/2):ℤ)*3^(i/2))) :=
    of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr (by omega)))
  refine ⟨by positivity,by positivity,hb,?_,?_,?_⟩
  · intro i hi hu
    rw [corr_eq hD,(h i hi).1 hu,Int.cast_zero]
  · intro i hi ho
    rw [corr_eq hD]
    exact_mod_cast (h i hi).2.1 ho
  · intro i hi he
    rw [corr_eq hD,E,ite_eq_left (Nat.even_iff.mpr he)]
    exact_mod_cast (h i hi).2.2 he

#print axioms symmetric
#print axioms odd_zero
#print axioms checked_correction
end Sharpness.Packing.Asym.FiniteWeights
