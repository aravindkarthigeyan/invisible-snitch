"""Exact certificate for the dual with unit charge and the shifted count."""
from fractions import Fraction as Q
from math import factorial
import dual19 as dual

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

dual.C = dual.S
height = dual.piecewise()
print(2*dual.N, "intervals checked. g(-1) =", height)
G = Q(119, 10)
assert 1 + height > G

F = Q(61336, 10000)
A = Q(826, 100)
h = A - 1
g = Q(8784, 1000)
c = Q(35, 100)
k = Q(84, 100)
theta = 1 / (1 + g - (1-c)*A)
R = 1 + A - c*A*theta
W = (1-c*theta)*k
assert R == Q(379919,44150)
assert (g-h)*(1-k) > (k*c - (1-c)*(1-k))*(h-F)
assert k*c - (1-c)*(1-k) > 0
assert W > R/G
assert W*F*(1+F) > 33
assert G > R and F*F > 33

E0 = Q(335075, 100000)
def exp_partial(t,n):
    return sum(t**j/factorial(j) for j in range(n))
assert E0 < exp_partial(Q(120919, 100000),14)
assert 2*R*E0 > Q(5766,100)
assert R*(E0-1) < 21
print("R =", R, "W =", W, "coefficient lower =", 2*R*E0)
