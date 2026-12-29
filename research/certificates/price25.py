"""One price for the last decrease. Run from this directory or by path."""
from fractions import Fraction as Q
import dual19 as verifier

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

verifier.C = 85*verifier.S//1000
assert verifier.C*1000 == 85*verifier.S
g = verifier.piecewise()
assert g > Q(7292,1000)
A = Q(76336,10000)
c = Q(85,1000)
theta = 1/(1+Q(7292,1000)-(1-c)*A)
assert 0 < theta < 1
coefficient = 2*(1+A-c*A*theta)
assert coefficient > Q(16274,1000)
print("g(-1) =", g, "weight =", theta, "coefficient =", coefficient)
