import SosZ30
import SosZ31
import SosZ32
import SosZ33
import SosZ34
import SosZ35
import SosZ36
import SosY3
import SosRegion

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 58000000
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS.D3

def A : ℤ := 14333329926761567455775730701799299831126131522901418329710873694248203755857903894978459978948837038337184470360789102305252273090192709030764248428292776480232102476327552185579501988876367276
def B : ℤ := 51028752260094056628913982732901645466174411289825576237705128312107820365798467032998658734023888652828295153401729189434893092527147724417946931663274017184541857340211065348818385583578141326

def region : Fin 7 → Code := ![box z0 18, box z1 16, box z2 16, box z3 16,
   box z4 16, box z5 16, box z6 16]

theorem ps : ∀ i, Positive (region i) := by
  intro i
  fin_cases i
  · exact z0_positive
  · exact z1_positive
  · exact z2_positive
  · exact z3_positive
  · exact z4_positive
  · exact z5_positive
  · exact z6_positive

theorem region_check : regionOk A B region Y = true := by decide +kernel

theorem bounds : 0 < A ∧ A < B ∧ B ≤ S * 16 := by decide +kernel

theorem sign {x y t : ℝ} (hx : iR A ≤ iR S * x) (hy : iR A ≤ iR S * y)
    (ux : iR S * x ≤ iR B) (uy : iR S * y ≤ iR B)
    (hg : t*t ≤ x*y) (ht : iR A ≤ iR S * (x+y-t-t)) :
    whole iR x y t Y < 0 :=
  region_spec ps region_check (by unfold iR;exact_mod_cast bounds.1.le)
    (by unfold iR;exact_mod_cast bounds.2.2) hx hy ux uy hg ht

#print axioms region_check
#print axioms sign
end Sharpness.Packing.CdLS.D3
