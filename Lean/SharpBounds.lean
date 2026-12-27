/- Exact rational inequalities in the uniform positivity proof, the Mellin strip
   and the low-dimensional normalization. Taylor and Machin bounds themselves
   are the elementary analytic inputs stated in the paper. -/
import Init

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace SharpBounds

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def taylor (x : Rat) (n : Nat) : Rat :=
  ((List.range (n+1)).map fun i => x^i/(fact i : Rat)).foldl (· + ·) 0

def atanPartial (q : Rat) (n : Nat) : Rat :=
  ((List.range n).map fun j =>
    (-1 : Rat)^j / ((2*j+1 : Nat) * q^(2*j+1) : Rat)).foldl (· + ·) 0

def πlo : Rat := 314159/100000
def πhi : Rat := 22/7

theorem machin :
    (314:Rat)/100 < πlo ∧
    πlo < 16*atanPartial 5 6 - 4*atanPartial 239 3 ∧
    16*atanPartial 5 7 - 4*atanPartial 239 2 < πhi :=
  by decide +kernel

theorem packing :
    (18398089:Rat)/10^8 * (4*πlo/3) - 770271/10^6 =
      (2892742151:Rat)/7500000000000 ∧
    (12914461:Rat)/10^8 * (πlo^2/2) - 636108/10^6 =
      (2388058006260541:Rat)/2000000000000000000 ∧
    770271/10^6 < (18398089:Rat)/10^8 * (4*πlo/3) ∧
    636108/10^6 < (12914461:Rat)/10^8 * (πlo^2/2) :=
  by decide +kernel

def e4Majorant (x : Rat) : Rat := 240*x*(1+4*x+x^2)/(1-x)^5

theorem circles :
    (173/100:Rat)^2 < 3 ∧
    taylor (314/100 * (173/100)) 20 > 200 ∧
    e4Majorant (1/200) < 2 ∧ (24:Rat)/199 < 1/8 ∧
    e4Majorant (1/2000) < 250/2000 ∧ (24:Rat)/1999 < 25/2000 :=
  by decide +kernel

theorem head :
    (3/8:Rat)+41/80 < 1 ∧ 26*((1:Rat)/8-4/41) < 1 ∧
    (1:Rat)-12+1/2+1 < -9 ∧ (1:Rat)-71/7 < -9 ∧
    taylor 9 21 > 8000 ∧ (1:Rat)+1/10+2/3 < 2 :=
  by decide +kernel

theorem tail :
    taylor (11/2) 21 > 945/4 ∧
    (7/6:Rat)^23 > 20*(8/7)^4 ∧ (7/6:Rat)^6 > 8/7 ∧
    (2:Rat)^5 ≥ 32 ∧ (3/2:Rat)^11 ≥ 32 ∧ (4/3:Rat)^17 ≥ 32 ∧
    (32:Rat) > 20*(8/7)^3 :=
  by decide +kernel

def c2 : Rat := 9/100

theorem center :
    (1:Rat)-1/9+1/25-1/49 > 908/1000 ∧
    (9/8:Rat)-2*(908/1000)/πhi < 548/1000 ∧
    2*πhi*c2 < taylor (-569/1000) 19 ∧
    ((-569:Rat)/1000 + 548/1000)/2 < -1/100 :=
  by decide +kernel

theorem halfWeight :
    (1:Rat)/(2*500-1) < 1/500 ∧
    (1:Rat)/32 + 1/1000 < 500/2000 ∧
    ((-569:Rat)/1000 + 548/1000)/2 = -(1/100+1/2000) ∧
    (113:Rat)/200 * (500+1/2) + 1/1000 < 3/5 * 500 ∧
    (113:Rat)/200 < 3/5 ∧ (9:Rat)/20*500 - 1 = 224 :=
  by decide +kernel

theorem far :
    4*πhi*c2 < taylor (13/100) 20 ∧
    (13:Rat)/100-9/10*(4/3) < -1 ∧
    (4/3:Rat)/taylor 6 20 < 1/100 ∧
    2/taylor (21/2) 20 < 1/1000 ∧ (9/100:Rat)*(4/3)>1/1000 :=
  by decide +kernel

theorem seam :
    (1:Rat)/12 + 2/1000 < 43/500 ∧ (43:Rat)/500 < c2 ∧
    (1 - 2*c2*πhi)^2 - 4*(1/12)*2*c2*πhi = 1/30625 ∧
    (5:Rat)-πhi/2 > 3 ∧
    (16+16/224)/(2*πlo*taylor 3 20) < 1/2 :=
  by decide +kernel

theorem oddModes : (3:Rat)/5*(1/24)=1/40 ∧ (1:Rat)/40<1 :=
  by decide +kernel

#print axioms machin
#print axioms packing
#print axioms circles
#print axioms head
#print axioms tail
#print axioms center
#print axioms halfWeight
#print axioms far
#print axioms seam
#print axioms oddModes

end SharpBounds
