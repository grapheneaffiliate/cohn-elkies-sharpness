"""Exact rational checks of the inequalities in uniform-positivity.md."""
from fractions import Fraction as F
from math import factorial


def require(ok, label):
    if not ok:
        raise ValueError(label)


def exp_lower(t):
    return sum(t**i/factorial(i) for i in range(22))


def margins(index_limit=41):
    x=F(1,2000)
    require(240*(1+4*x+x*x)/(1-x)**5<250 and 24/(1-x)<25,"small circle")
    require(F(3,8)+F(index_limit,80)<1,"coefficient budget")
    require(26*(F(1,8)-F(4,41))<1 and 1-12+F(1,2)+1 < -9,"early exponent")
    require(1-F(71,7)<-9,"late exponent")
    require(exp_lower(F(9))>8000,"head ratio")
    require(1+F(1,10)+F(2,3)<2,"induction")
    require(F(24,199)<F(1,8),"Delta maximum")
    require(exp_lower(F(11,2))>F(945,4),"tail ratio")
    require(F(7,6)**23>20*F(8,7)**4 and F(7,6)**6>F(8,7),"large j")
    for j in (1,2,3):
        require(F(j+1,j)**(6*j-1)>=32>20*F(8,7)**3,"small j")
    # k=72, j=6, n=7 lies on the splice, with i=6 available.
    require(7*6==6*7 and F(10*18-29*6,80)-F(71,7)<-9,"splice witness")
    print("PASS rational margins and the k=72 splice witness")


def direct_check():
    count=0
    for m in range(3,126):
        j=m//3
        for n in range(2,7*j//6+1):
            for i in range(1,min(j,n-1)+1):
                # Cross-multiply by 80(n-i)n, strictly positive in this loop.
                require((10*m-29*i)*n-80*(4*m-1)*(n-i)<-9*80*(n-i)*n,
                        "Cauchy exponent")
                count+=1
    require(count==45213,"triple count")
    print("PASS supplementary direct exponent checks",count)


if __name__=="__main__":
    margins()
    direct_check()
    try:
        margins(50)
    except ValueError as exc:
        require(str(exc)=="coefficient budget","wrong rejection")
        print("PASS rejected corrupted index bound")
    else:
        raise RuntimeError("accepted corrupted bound")
