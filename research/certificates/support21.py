"""Integer and rational certificate for Round 21.

Run with Python 3 and assertions enabled. No numerical ODE or sampled
trajectory enters the proof. The interpolation penalties in slope_bound
apply to the full offset and angle intervals.
"""
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from fractions import Fraction as Q
from math import factorial
# no grid input represents a trajectory
def lowerpi():
 def atan(x):
    up=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(15))
    return up-x**31/31,up
 p=16*atan(Q(1,5))[0]-4*atan(Q(1,239))[1]
 u=16*atan(Q(1,5))[1]-4*atan(Q(1,239))[0]
 assert Q(3141592653589793,10**15)<p<u<Q(3141592653589794,10**15)
 return p
pi=lowerpi()
W=10**12
T=10**10
def grid(n):
 for j in range(n+1):
    # cosine argument error < 10^-15.
    x=Q(3141592653589793*j,10**15*n)
    y=sum((-1)**r*x**(2*r)/factorial(2*r) for r in range(15))
    # Taylor through degree 29
    assert Q(22,7)**30/factorial(30)<Q(1,10**15)
    yield max(-W,min(W,int(W*y)))

def coeff(j,N,table):
 for row0,row1 in zip(table,table[1:]):
    lo,hi=row0[0],row1[0]
    a=(2*j+1)*1000-2*lo*N
    b=2*(hi-lo)*N
    if 0<=a<=b:
        return tuple((l*(b-a)+r*a)//b for l,r in zip(row0[1:],row1[1:]))
 raise ValueError

S1=[
(0,1000,0,0,0,1000),(45,1001,49,2,0,1200),(140,1005,140,15,0,1530),(220,1012,226,37,6,1920),
(300,1022,306,67,15,2290),(370,1033,381,102,28,2550),(430,1043,450,140,44,2630),
(490,1053,513,182,66,2500),(550,1062,573,228,92,2170),(600,1072,634,279,124,1720),
(640,1086,698,337,159,1220),(690,1103,767,400,195,883),(730,1106,802,425,204,876),
(770,1100,818,436,204,859),(810,1096,838,456,211,857),(840,1083,839,460,211,847),
(870,1058,814,446,201,831),(900,1038,800,444,202,829),(930,997,746,414,191,823),
(960,925,637,356,175,832),(990,641,154,52,56,938),(1000,600,90,20,40,900)]
def slope_bound(j,N,X,row):
 a,b,d,e,L=row
 assert 0<=a<=1110 and 0<=b<=840 and 0<=d<=470 and 0<=e<=220 and 0<=L<=3000
 # Nonnegative Bernstein coefficients on [-1,0] and [0,1].
 def h_poly(x): return a+b*x+d*(2*x*x-1)+e*(4*x**3-3*x)
 def h_prime(x): return b+4*d*x+e*(12*x*x-3)
 for k in (-1,0):
    assert min(h_poly(k),h_poly(k+1),3*h_poly(k)+h_prime(k),
               3*h_poly(k+1)-h_prime(k+1)) >= 0
 Hden=1000*W**3
 den=2*Hden**3*W*N*N
 norm=N*W
 denom=den*norm**2
 totals=[0,0];slopes=[0,0]
 for i,x in enumerate(X):
    h=(a-d)*W**3+(b-3*e)*x*W**2+2*d*x*x*W+4*e*x**3
    assert h>=0
    g=x*h-(W*W-x*x)*((b-3*e)*W*W+4*d*x*W+12*e*x*x)
    A=(3*h-2*L*W**3)*Hden**2*N*N
    B=h**3
    C=3*h*h*g*N
    wt=1 if i in (0,len(X)-1) else 2
    for ind,z in enumerate((j,j+1)):
        P=norm-z*x
        r=max(0,N-j-1-N//128)*W
        assert 0<=r<=P
        a1=(A-(N*N-z*z)*B)*W*norm
        c=C*z
        slope=0
        if c>=0 and a1+2*c*r>=0:
            slope=(a1+2*c*r)*norm*T//denom
            val=(-c*r*r*T)//denom
        elif c<0 and a1+c*P>0:
            slope=(a1+c*P)*norm*T//denom
            val=0
        elif c>0 and 2*c*r < -a1 < 2*c*P:
            val=(-a1*a1*T)//(4*c*denom)
        else:
            val=P*(a1+c*P)*T//denom
        totals[ind]+=wt*val
        slopes[ind]+=wt*slope
 n=len(X)-1
 # bound second derivative with respect to angle and to normalized offset.
 loss=Q(8000*10,12*n*n)+Q(2000,8*N*N)+Q(1,10**6)
 return L*T//1000,[(k//(2*n)-int(loss*T)-1,b//(2*n)) for k,b in zip(totals,slopes)]
def compute2(N,n):
 X=list(grid(n))
 rows=[slope_bound(j,N,X,coeff(j,N,S1)) for j in range(N)]
 V=T
 for i in range(N):
    ratio=(V*(2*N-i-1))//(2*N)
    s=min(max(c+b*ratio//T+m*(N-i-1)//N,ratio*N//(N+j+1)) for j,(b,pairs) in enumerate(rows[:i+1]) for c,m in pairs)
    s=max(s,ratio*N//(N+i+1))
    V+=s*(2*N)//((2*N-i)*(2*N-i-1))

 assert V>1764*(T//1000)
 return Q(V,T)

def certify_tangent():
    # m = 299/625. Bound f(m), F by the closed forms in round 3.
    from math import isqrt
    def boxes(x):
        k=isqrt((x.numerator*10**18)//x.denominator)
        return Q(k,10**9),Q(k+1,10**9)
    def atan(x):
        assert 0<x<Q(13,20)
        u=sum((-1)**r*x**(2*r+1)/(2*r+1) for r in range(21))
        return u-x**43/43,u
    def lowexp(x):
        assert 0<x<1
        return sum(x**k/factorial(k) for k in range(16))
    x=Q(299,625)
    a,b=boxes(1-x*x)
    c,d=boxes(Q(15))
    pi0,pi1=Q(3141592653589793,10**15),Q(3141592653589794,10**15)
    # theta through arctan(1/w)
    low=pi0/2-atan(d*x/(4*a-x))[1]+atan(1/d)[0]
    high=pi1/2-atan(c*x/(4*b-x))[0]+atan(1/c)[1]
    g0,g1=boxes(1-b*x/2)[0],boxes(1-a*x/2)[1]
    f0=g0*lowexp(low/d)
    f1=g1*(lowexp(high/c)+Q(2,factorial(16)))
    k0=f0*a/(2-x*a)
    k1=f1*b/(2-x*b)
    F0=lowexp(pi0/d)
    assert 0 < k0 <= k1 < 1

    assert min(f0+x*k0,F0-k1)>Q(15638,10000)

if __name__=="__main__":
    certify_tangent()
    L = compute2(1024,1792)
    C = 2+4*pi*Q(15638,10000)*L
    assert C > Q(1833,50)
    print("Normalized perimeter bound =",L)
    print("The half-speed lower bound exceeds 36.66.")
