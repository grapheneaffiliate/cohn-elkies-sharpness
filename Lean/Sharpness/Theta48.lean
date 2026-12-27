import Sharpness.ThetaBern36
import Sharpness.ThetaPowers36

/-! A complete two-sided certificate in dimension 48. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
noncomputable section
namespace Sharpness.Packing.Asym.D48
open Tables ThetaParity FiniteWeights

def p : Row := [65536,393216,1007616,1433600,1231200,648576,407616,648576,1231200,1433600,1007616,393216,65536]
def P : Row := [1,0,0,52416000,39007332000,6609020221440,437824977408000,15173208925056000,327259384199748000,4913603518247424000,55439899840480296960,496425571825135680000,3672747716246756784000]
def W : Row := [75501103803745090465869257581723648,453006622822470542795215545490341888,1160829470982580765912739835319001088,1651586645706923853940890009600204800,1418410629320845876794101408914461600,747195494089016354278436578450378368,469596220826223126149532520982611264,747195494089016354278436578451026944,1418410629320845876794101408915692800,1651586645706923853940890009601638400,1160829470982580765912739835320008704,453006622822470542795215545490735104,75501103803745090465869257581789184]
def c : ℝ := 65520/236364091

theorem base_check : baseOk 12 p = true := by decide +kernel

theorem profile_check : profileOk tabU tabV 12 65536 p P = true := by decide +kernel

theorem budget_check :
    4 * Cusp.budget 12 131040 236364091 (el P) < 131040 * (12+1)^(12-1) := by
  decide +kernel

theorem prefix_ok : Prefix 3 6 (scaled p 65536) (el P) 131040 236364091 c := by
  refine ⟨by decide,by decide,by decide,symmetric _ base_check,odd_zero _ base_check,
    rfl,?_,profile_fits powU powV (by decide) (by decide) (by decide) profile_check,
    by decide,by decide,?_,budget_check,by norm_num [c],?_⟩
  · intro j hj hu
    interval_cases j <;> rfl
  · norm_num [bern24]
  · intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> norm_num [P,c,el]

theorem check_left : corrOk 3 6 (el W) p 1152055416927262732938678857143 40054431 = true := by
  decide +kernel

theorem check_right : corrOk 3 6 (rev 12 W) p 1152055416927262732938678857144 40212051 = true := by
  decide +kernel

def certificate : ThetaCertificate 48 where
  n := 6
  dim := rfl
  a := 131040
  b := 236364091
  p := scaled p 65536
  P := el P
  c := c
  w := fun j => (el W j : ℝ)
  first := 1152055416927262732938678857143 * 65536
  second := 1152055416927262732938678857144 * 65536
  H := 40054431
  K := 40212051
  base := prefix_ok
  left := checked_correction (D:=65536) (c:=c) (by decide) (by decide) (by norm_num [c]) check_left
  right := checked_correction (D:=65536) (c:=c) (by decide) (by decide) (by norm_num [c]) check_right
  larger := by norm_num

theorem strict : 1 < LP 48 (radius 48) := certificate.strict

#print axioms profile_check
#print axioms budget_check
#print axioms prefix_ok
#print axioms check_left
#print axioms check_right
#print axioms strict
end Sharpness.Packing.Asym.D48
