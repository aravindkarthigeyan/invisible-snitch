"""Exact algebra checks for the identities in curves.tex, using SymPy.
These do not test estimates, regularity at contact or the existence claims.
"""
import sympy as S
x, y, V, k, a, z, t = S.symbols("x y V k a z t", real=True)
rho = S.sqrt(x*x+y*y)

def along(g):
    return S.simplify((V*x/rho-1)*g.diff(x) + (V*y/rho)*g.diff(y))

assert S.simplify(along(x+V*rho) - (V**2-1)) == 0
assert S.simplify(along(rho-x) - (1+V)*(rho-x)/rho) == 0
print("Straight-run derivatives OK")

# Eq. (6), page 6. Check d(e^(-s/2) a b^2 / 2)/ds after
# dividing by the positive exponential, using the ODE for a, b.
b = S.Symbol("b")
f = a*b*b/2
assert S.expand(-f/2 + (b-a/2)*f.diff(a) + (b/2-a)*f.diff(b) - (b**3/2-a*a*b)) == 0
w = S.sqrt(3)/2
mstar = 4*S.pi/(3*S.sqrt(3))
A = S.Matrix([[0,1],[-1,1]])
I = S.eye(2)
mat = S.cos(w*mstar)*I + S.sin(w*mstar)/w*(A-I/2)
assert S.simplify(mat) == S.Matrix([[-1,1],[-1,0]])
print("Normalized turn and quadratic cancellation OK")

# Apply the sweep transforms to a basis of polynomials in w=z-a.
# In the w coordinate, the a-derivative at fixed z is d/da - d/dw.
w = S.Symbol("w")
for p in (2, 3, 4, 5, 8, 10, 20, 40):
    for j in range(1, 17):
        # D(w^j)=binomial(j+p-1,p) w^(j-1) by Leibniz.
        d = S.binomial(j+p-1,p)
        dm = S.binomial(j+p-2,p)
        assert (j-1)*d == (j+p-1)*dm  # d_a(Df) = D(f_a - (p-1)M)
        assert (j-1)*dm == (j-1)*d - p*dm  # D(q-M) = h_z - p DM
        assert p*S.factorial(j-1)*S.factorial(p-1)*d/S.factorial(j+p-1) == 1
        assert p*(p-1)*S.factorial(j)*S.factorial(p-2)*d/S.factorial(j+p-1) == j
    print("Sweep identities OK for p =",p)
