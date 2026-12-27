import Sharpness.Theta32Rows
import Sharpness.Theta32Budget
import Sharpness.ThetaTable

/-! The dimension 32 polynomial and its finite evaluation. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
noncomputable section
namespace Sharpness.Packing.Asym.D32
open Sharpness.ThetaFour Sharpness.Tables

def rT : Row := [1,8,24,32,24,48,96,64,24,104,144,96,96,112,192,192,24]
def uT : Row := [1,0,24,0,24,0,96,0,24,0,144,0,96,0,192,0,24]
def vT : Row := [0,8,0,32,0,48,0,64,0,104,0,96,0,112,0,192,0]
def u2T : Row := [1,0,48,0,624,0,1344,0,5232,0,6048,0,17472,0,16512,0,42096]
def v2T : Row := [0,0,64,0,512,0,1792,0,4096,0,8064,0,14336,0,22016,0,32768]
def eT : Row := [1,0,240,0,2160,0,6720,0,17520,0,30240,0,60480,0,82560,0,140400]
def e2T : Row := [1,0,480,0,61920,0,1050240,0,7926240,0,37500480,0,135480960,0,395301120,0,1014559200]
def e4T : Row := [1,0,960,0,354240,0,61543680,0,4858169280,0,137745912960,0,2120861041920,0,21423820362240,0,158753769048000]
def diffT : Row := [1,0,-16,0,112,0,-448,0,1136,0,-2016,0,3136,0,-5504,0,9328]
def d2T : Row := [1,0,-32,0,480,0,-4480,0,29152,0,-140736,0,525952,0,-1580800,0,3994080]
def v2d2T : Row := [0,0,64,0,-1536,0,16128,0,-94208,0,309120,0,-387072,0,-1071616,0,5406720]
def corrT : Row := [0,0,64,0,13824,0,-214272,0,888832,0,3335040,0,-46282752,0,180637184,0,-260997120]
def resT : Row := [1,0,0,0,146880,0,64757760,0,4844836800,0,137695887360,0,2121555283200,0,21421110804480,0,158757684004800]

def quad := U^2 + ((3:ℤ):ℝ) • (V^2)
def poly := (quad^2)^2 + ((-15:ℤ):ℝ) • (quad * (V^2 * ((U^2-V^2)^2)))

theorem poly_eq : homogeneous 8 (toUV 8 p) U V = poly := by
  have repl : homogeneous 8 (toUV 8 p) U V =
      homogeneous 8 (fun i => ([1,0,-3,0,39,0,183,0,36] : List ℝ)[i]?.getD 0) U V := by
    unfold homogeneous
    apply Finset.sum_congr rfl
    intro i hi
    rw [p_uv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [repl]
  norm_num [homogeneous,Finset.sum_range_succ,poly,quad,Algebra.smul_def]
  simp only [map_ofNat]
  ring

theorem poly_check (hr : Fits 16 (PowerSeries.mk rawCount) rT) : Fits 16 poly resT := by
  have hu : Fits 16 U uT := by
    simpa only [U,PowerSeries.coeff_mk] using hr.parity (t:=uT) 0 (by decide +kernel)
  have hv : Fits 16 V vT := by
    simpa only [V,PowerSeries.coeff_mk] using hr.parity (t:=vT) 1 (by decide +kernel)
  have hu2 := hu.sq (t:=u2T) (by decide +kernel)
  have hv2 := hv.sq (t:=v2T) (by decide +kernel)
  have he := hu2.combine hv2 (t:=eT) 3 (by decide +kernel)
  have he2 := he.sq (t:=e2T) (by decide +kernel)
  have he4 := he2.sq (t:=e4T) (by decide +kernel)
  have hd := hu2.sub hv2 (t:=diffT) (by decide +kernel)
  have hd2 := hd.sq (t:=d2T) (by decide +kernel)
  have hvd := hv2.mul hd2 (t:=v2d2T) (by decide +kernel)
  have hc := he.mul hvd (t:=corrT) (by decide +kernel)
  exact he4.combine hc (t:=resT) (-15) (by decide +kernel)

theorem prefix_link (hr : Fits 16 (PowerSeries.mk rawCount) rT) (j : ℕ) (hj : j ≤ 8) :
    profile 8 p (2*j) = (P j : ℝ) := by
  have he : profile 8 p = coeffs poly := by
    rw [← poly_eq,coeffs_homogeneous]
    rfl
  have ht : el resT (2*j) = P j := by interval_cases j <;> rfl
  rw [he,coeffs,poly_check hr (2*j) (by omega),ht]

theorem reject_changed_end :
    check 16 (resT.set 16 0) (fun j => el e4T j + -15 * el corrT j) = false := by
  decide +kernel

#print axioms poly_eq
#print axioms poly_check
#print axioms prefix_link
#print axioms reject_changed_end
end Sharpness.Packing.Asym.D32
