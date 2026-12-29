"""Rational lower bound for the limiting coefficient in Round 17.
Run directly with Python 3. No floating point operations.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def exp_lower(t):
    return sum(t**n/factorial(n) for n in range(14))

def atan_bounds(x):
    # alternating sums at 0 < x < 1
    upper=sum((-1)**n * x**(2*n+1)/(2*n+1) for n in range(11))
    return upper-x**23/23, upper

# pi/4 = 4 atan(1/5) - atan(1/239)
p=16*atan_bounds(Q(1,5))[0]-4*atan_bounds(Q(1,239))[1]
q=Q(173206,100000)
assert q*q>3
F=Q(613,100)
assert exp_lower(p/q)>F
assert exp_lower(p/(3*q))>Q(9,5)

def lower_log(z,n=20):
    w=min(z,Q(9,10))
    result=0
    for j in range(n):
        x=Q(j,n)
        t=isqrt((10000*(n*n-(j+1)**2))//(n*n))
        assert (t*n)**2<=10000*(n*n-(j+1)**2)
        s=Q(t,100)
        c=Q(9,5)*w*x*(1+x+x*x)
        result+=s*(c/(2+c)/(1-x*s))**2/(2*n)
    return result

def certify():
    for i in range(50):
        L=lower_log(Q(i,50))
        for z in (Q(i,50),Q(i+1,50)):
            assert 2*(2+F)*(1+F*z*(1+L))>15*(1+(1+F)*z)
    print("Limiting coefficient exceeds 15. All rational comparisons passed.")

if __name__=='__main__':
    certify()
