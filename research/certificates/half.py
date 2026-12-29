"""Exact algebraic inequalities for the round 8 graph. Standard Python 3.
Run with assertions enabled. No floating arithmetic or ODE discretization.
"""
from math import isqrt

if not __debug__:
    raise RuntimeError("Please run without -O")
W = 1 << 72
R = 160
N = R**3

def root(x, k):
    """Integer floor kth root with a direct check."""
    assert x >= 0
    if k == 2:
        n = isqrt(x)
    elif x == 0:
        n = 0
    else:
        n = 1 << ((x.bit_length() + k - 1) // k)
        while True:
            v = ((k-1)*n + x//n**(k-1))//k
            if v >= n:
                break
            n = v
    assert n**k <= x < (n+1)**k
    return n

class I:
    """Closed interval [l/W,u/W]."""
    def __init__(self, l, u):
        assert type(l) is int and type(u) is int and l <= u
        self.l, self.u = l, u
    def __neg__(a):
        return I(-a.u,-a.l)
    def __add__(a,b):
        if isinstance(b,J):
            return NotImplemented
        b = c(b)
        return I(a.l+b.l,a.u+b.u)
    __radd__ = __add__
    def __sub__(a,b):
        return a + (-b)
    def __rsub__(a,b):
        return b + (-a)
    def __mul__(a,b):
        if isinstance(b,J):
            return NotImplemented
        b = c(b)
        p = a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u
        return I(min(p)//W,-(-max(p)//W))
    __rmul__ = __mul__
    def inv(a):
        assert a.l > 0
        return I((W*W)//a.u,-(-(W*W)//a.l))
    def __truediv__(a,b):
        if isinstance(b,J):
            return NotImplemented
        return a*c(b).inv()
    def __rtruediv__(a,b):
        return b*a.inv()
    def pow(a,n,k):
        assert 0 < n <= k and a.l >= 0
        return I(root(a.l**n * W**(k-n),k),root(a.u**n * W**(k-n),k)+1)
    def __pow__(a,n):
        return c(1) if n == 0 else a*a**(n-1)
    def cap(a,b):
        return I(max(a.l,b.l),min(a.u,b.u))
    def ab(a):
        return max(abs(a.l),abs(a.u))
    def mid(a):
        m = (a.l+a.u)//2
        return I(m,m)
    def __repr__(a):
        return f'[{a.l*100000//W},{-(-a.u*100000//W)}]/100000'

def c(a):
    return a if isinstance(a,I) else I(W*a,W*a)
def box(l,u):
    return I(l*W,u*W)

class J:
    """Interval enclosures of Taylor coefficients through order 3."""
    def __init__(self,a,b=0,d=0,e=0):
        self.v = list(map(c,(a,b,d,e)))
    def __getitem__(a,n):
        return a.v[n]
    def __neg__(a):
        return J(*(-x for x in a.v))
    def __add__(a,b):
        b = j(b)
        return J(*(x+y for x,y in zip(a.v,b.v)))
    __radd__ = __add__
    def __sub__(a,b):
        return a + (-b)
    def __rsub__(a,b):
        return b + (-a)
    def __mul__(a,b):
        if not isinstance(b,J):
            return J(*(x*b for x in a.v))
        return J(*(sum(a[i]*b[n-i] for i in range(n+1)) for n in range(4)))
    __rmul__ = __mul__
    def inv(a):
        y = J(a[0].inv())
        for n in range(1,4):
            y.v[n] = -y[0]*sum(a[i]*y[n-i] for i in range(1,n+1))
        return y
    def __truediv__(a,b):
        return a*(b.inv() if isinstance(b,J) else c(b).inv())
    def __rtruediv__(a,b):
        return b*a.inv()
    def __pow__(a,n):
        return J(1) if n == 0 else a*a**(n-1)
    def pow(a,r,s):
        y = J(a[0].pow(r,s))
        for n in range(1,4):
            y.v[n] = sum(((s+r)*i-s*n)*a[i]*y[n-i] for i in range(1,n+1))/(s*n*a[0])
        return y

def j(a):
    return a if isinstance(a,J) else J(a)

def implicit(f,y,fy):
    h = J(y)
    for k in range(1,4):
        h.v[k] = -f(h)[k]/fy
    return h

def locate(f,domain,deriv):
    """f increasing, a real root in domain and f' in deriv."""
    y = domain
    for _ in range(6):
        m = y.mid()
        y = y.cap(m - f(m)/deriv(y))
    return y

def prefix(t):
    t = J(t,1)
    z = (1-t*t)*c(4).pow(1,3).inv()
    P = c(1)/2 + 4*z*(1+z+z*z)/((1-z)*(1+2*z+3*z*z))
    v = (1-t*t+t**4/3).pow(1,2)
    qp = (1-t*t)**2/v
    qm = t[0].mid()
    q = J(qm*(1-qm*qm+qm**4/3).pow(1,2) + qp[0]*(t[0]-qm),
          qp[0],qp[1]/2,qp[2]/3)
    L = q*q
    C = 9*(1+L)/(80*P)
    def eq(u,l,b):
        return u-1 - l*(u.inv()**3-1)/3 + b
    y = locate(lambda u: eq(u,L[0],C[0]),box(775,1000)/1000,
               lambda u: 1+L[0]/u**4)
    lam = implicit(lambda u: eq(u,L,C),y,1+L[0]/y**4)
    Q = q/lam**2
    S = 24+P*lam*(1+Q**2)/(1+L)
    A = S*(1-4*Q**2/(1+Q**2))
    K = Q*(S/(1+Q**2)/(1+A/N)).pow(2,3)
    def rhs(r,k):
        h = r*r/R**4
        return k*(1-4*h).pow(2,3)/(1-h).pow(1,6)
    def deriv(r):
        g = r*r/R**4
        return 1+rhs(r,K[0])*r/(3*R**4)*(16/(1-4*g)-1/(1-g))
    y = box(-10,10)
    assert rhs(y,K[0]).ab() < 10*W
    for _ in range(4):
        y = y.cap(rhs(y,K[0]))
    r = implicit(lambda u: u-rhs(u,K),y,deriv(y))
    D = (A+4*r*r/R)/(1-4*r*r/R**4)
    return r,D

rm,cm = (j[0] for j in prefix(c(1)))
am = (1-rm*rm/R**4).pow(1,2)

def coordinates(t):
    r,C = prefix(t)
    a = (1-r*r/R**4).pow(1,2)
    e = r*am+rm*a
    h = a*am-r*rm/R**4
    d = (1+C/N)**2*e*h**3
    b = 3*(C-cm)/2-2*(1+C/N)*e**2/R
    return d,b

def front(t):
    d,b = coordinates(t)
    for f,g in zip((d,b),coordinates(t.mid())):
        for i in (2,1,0):
            f.v[i] = f[i].cap(g[i]+(i+1)*f[i+1]*(t-t.mid()))
    assert d[1].l > W,(t,d[1])
    b1 = b[1]/d[1]
    b2 = 2*(b[2]-b1*d[2])/d[1]**2
    b3 = 6*(b[3]-b1*d[3]-b2*d[1]*d[2])/d[1]**3
    return d[0],b[0],b1,b2,b3

def graph(data):
    d,b,b1,b2,b3 = data
    d = d.cap(box(0,12))
    z = d.pow(1,2)
    # m = b(d)/d, n = (b'(d)-m)/d, continuous at zero
    n = box(-15,15)
    m = b1-d*n
    if d.l > 0:
        m = m.cap(b/d)
        n = n.cap((b1-m)/d)
    h = J(z*m,2*b1-m,z*(2*b2-n),4*d*b3/3+n)/R**2
    assert h[0].ab()*10 <= W
    def eq(u):
        return (3*u-u.inv()**3)/2
    def deriv(u):
        return 3*(1+u.inv()**4)/2
    y = locate(lambda u: eq(u)-h[0],box(7,9)/10,deriv)
    u = implicit(lambda u: eq(u)-h,y,deriv(y))
    a = c(3).pow(1,2)
    x = J(z,1)*(u-h+a/u)
    y = J(z,1)*(a*(u-h)-1/u)
    assert x[1].l > 2*W
    p1 = y[1]/x[1]
    p2 = 2*(y[2]-p1*x[2])/x[1]**2
    p3 = 6*(y[3]-p1*x[3]-p2*x[1]*x[2])/x[1]**3
    return x[0],p1+x[0]*p2/2,(3*p2+x[0]*p3)/2

def main(n):
    vals = [front(box(i,i+1)/n) for i in range(-n,n)]
    def hull(xs):
        return [I(min(v.l for v in a),max(v.u for v in a)) for a in zip(*xs)]
    b = hull(vals)
    print('d, b and derivatives',b)
    assert b[0].u < 12*W and b[3].ab() <= 30*W
    assert cm.ab() < 100*W
    a = hull([graph(v) for v in vals])
    print('x, initial datum, derivative',a)
    assert a[0].u < 11*W and a[1].ab()*1000 < 32*W and a[2].ab()*11 < 20*W
    print('All exact inclusions checked.')

if __name__ == '__main__':
    main(2048)
