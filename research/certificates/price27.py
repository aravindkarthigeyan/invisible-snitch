"""Round 27. Exact scalar checks. Run with Python 3 and assertions enabled."""
from fractions import Fraction as Q
from math import isqrt, factorial
import dual19 as dual

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def exp_lower(t):
    return sum(t**j/factorial(j) for j in range(20))

a = Q(37,100)
N = 2000
total = Q(0)
for j in range(37*N//100,N):
    s = Q(isqrt((N*N-(j+1)**2)*10**12),N*10**6)
    total += s/(N-j*s)
assert total > Q(76,100)
assert exp_lower(Q(76,100)) > Q(21264,10000)
x = Q(6,5)
assert 1-x**2/2+x**4/24-x**6/720+x**8/40320 < a
assert x**2 < Q(13,10)**2*(1-a*a)
x = Q(76,100)
F = Q(61336,10000)
h = Q(726,100)
assert h/F < Q(1184,1000)
assert 1-Q(2)/h < Q(73,100)
assert a+(1-a*a)/(2*Q(1184,1000)) > 1-x**2/2+x**4/24
r = Q(19,5)
assert ((1+h)/(1+r))**24*(r/F)**19 < exp_lower(Q(79,20))
print("Scalar and logarithm comparisons passed.")

dual.C = 35*dual.S//100
assert dual.C*100 == 35*dual.S
actual = dual.piecewise()
g = Q(8784,1000)
assert actual > g
A = 1+h
c = Q(35,100)
theta = 1/(1+g-(1-c)*A)
assert 0 < theta < 1
coefficient = 2*(1+A-c*A*theta)
assert coefficient > Q(1721,100)
print("g(-1) =", actual, "weight =", theta, "coefficient =", coefficient)
