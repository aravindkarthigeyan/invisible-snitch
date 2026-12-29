"""Exact piecewise affine dual bound. Run with Python 3, assertions on.
All knot and cubic tests use integers. The last comparison uses rationals.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

N = 8192
K = 2**24
B = 100000
V = B-1
S = K*N*B
C = 39*S//1000
assert C*1000 == 39*S


def valid(j, f, k):
    """On [(j-1)/N, j/N] use f/(K*N) at the right, slope -k/K."""
    m = max(abs(j), abs(j-1))
    A = V*(f+k*j)
    if A <= 0:
        return False
    kk = k*N*B*(k*N*B+C)
    # Cubic after multiplication by S^2 N^2.
    a = C*A*N*N
    b = A*A*(N*N-m*m)-kk*N*N
    g = -C*A*m*m
    d = kk*m*m
    assert a > 0 and g < 0 and d >= 0
    if 3*a+2*b+g >= 0:
        return a+b+g+d >= 0
    disc = 18*a*b*g*d-4*b**3*d+b*b*g*g-4*a*g**3-27*a*a*d*d
    return disc <= 0


def piecewise():
    f = K*N
    for j in range(N, -N, -1):
        low, high = 0, 16*K
        # Search is only a way of selecting a slope. Check the actual
        # selected slope again. No monotonicity of valid() is needed.
        while high > low+1:
            k = (low+high)//2
            if valid(j, f, k):
                low = k
            else:
                high = k
        assert valid(j, f, low)
        f += low
    return Q(f, K*N)


def coefficient():
    def atan(x):
        up = sum((-1)**n*x**(2*n+1)/(2*n+1) for n in range(11))
        return up-x**23/23, up
    pi_lower = 16*atan(Q(1,5))[0]-4*atan(Q(1,239))[1]
    sqrt3_upper = Q(1732051, 1000000)
    assert sqrt3_upper**2 > 3
    z = pi_lower/sqrt3_upper
    f1 = sum(z**n/factorial(n) for n in range(15))
    assert f1 > Q(61336,10000)
    g = piecewise()
    assert g > Q(6856,1000)
    assert 2*(1+min(g, Q(961,1000)*(1+f1))) > Q(1571,100)
    print(2*N, "intervals passed. g(-1) =", g)
    print("The limiting lower coefficient exceeds 1571/100.")


if __name__ == "__main__":
    coefficient()
