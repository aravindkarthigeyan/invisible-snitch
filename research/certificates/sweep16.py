"""Finite interval proof of the large-gap bounds in the round 16 sweep.
Use half.py's outward-rounded integer interval operations."""
from half import I,W,box

def check(a,b):
    # a=M/m, b=Q/m >= 0 by reflection. h_*/m and h/m in [-1,1].
    if ((a+b/2)**2+b).l>W:
        return True
    # -2 B/m^2, B'/m, B'', and (1/2) B''' m
    u=(box(0,1)-a*a)/(box(1000,1013)/1000)
    v=a*(box(980,1007)/1000)
    w=box(940,1007)/1000
    z=box(-61,61)/1000
    A=u+3*v*b
    if A.ab()>3*W: return False
    D=[-1-a-b,1-a-b]
    for d in D:
        n=A*d-v*b*b+w*b**3/2
        if n.ab()*10>45*W: return False
        for e in D:
            P=6*v*d*e+(-9*v*b+6*w*b*b-3*A)*(d+e)/2+3*v*b*b-3*w*b**3+z*b**4
            if P.ab()>40*W: return False
    return True

def piece(a,b,depth=0):
    if check(a,b): return 1
    assert depth<24,(a,b)
    if a.u-a.l>b.u-b.l:
        m=(a.l+a.u)//2
        return piece(I(a.l,m),b,depth+1)+piece(I(m,a.u),b,depth+1)
    m=(b.l+b.u)//2
    return piece(a,I(b.l,m),depth+1)+piece(a,I(m,b.u),depth+1)

if __name__=='__main__':
    print('Boxes checked for normalized A, N, P',piece(box(-1,1),box(0,1)))
