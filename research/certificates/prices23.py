"""Extra scalar prices in round 23. Uses only exact integers and fractions."""
import dual19 as dual
from fractions import Fraction as Q
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

for j, bound in [(15, 6529), (70, 7160)]:
    dual.C = j*dual.S//1000
    assert dual.C*1000 == j*dual.S
    rate = dual.piecewise()
    assert rate > Q(bound, 1000)
    print("c =", Q(j,1000), "g(-1) =", rate, ">", Q(bound,1000))

N = 200
total = 0
for j in range(3*N//5, N):
    s = Q(isqrt((N*N - (j+1)**2)*10**12), N*10**6)
    total += s / (N-j*s)
assert total > Q(406, 1000)
assert sum(Q(406, 1000)**n/factorial(n) for n in range(6)) > Q(3,2)
assert 1-Q(94,100)**2/2+Q(94,100)**4/24 < Q(3,5)
print("f_1(3/5) > 3/2, arccos(3/5) < 94/100")
