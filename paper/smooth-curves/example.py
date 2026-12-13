"""Reproduce the two panels on the example page, using the exact straight-run
formulas. Requires numpy, scipy and matplotlib. No target path is time-stepped.
"""
from pathlib import Path
import numpy as np
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

out = Path(__file__).resolve().parent
# Initial coordinates are (4 cos(s), sin(s) + 8 cos(s)^2).
q = lambda u: u*u + (6*u-8*u*u)**2 - 1
u = np.array([brentq(q, x, y) for x,y in [(0,3/8),(3/8,3/4),(3/4,1)]])
hits = u[:,None]*np.array([4., 6.])
axis = np.array([2., 3.])/np.sqrt(13)
basis = np.array([axis, [-axis[1],axis[0]]])
s0 = np.arctan2(6*u[0]-8*u[0]**2, u[0])
d = np.linalg.norm(hits[0])
V = .5
# Cosine mesh resolves the two transverse sides of the first landing.
t = np.linspace(0,np.pi,6401)
s = s0 + np.pi*(1-np.cos(t))
front = np.column_stack([4*np.cos(s),np.sin(s)+8*np.cos(s)**2])
front[[0,-1]]=hits[0]
z,y = basis @ front[1:-1].T
rho = np.hypot(z,y)
b = z+V*rho-(1+V)*d
# P = rho-z. Rationalize G near both axes.
G = np.empty_like(y)
pos = z>=0
G[pos] = np.cbrt(y[pos]*(rho[pos]+z[pos]))
G[~pos] = y[~pos] / np.cbrt(rho[~pos]-z[~pos])
# At arrival c*P - (1+V)*G^2/P^(1/3) = -2*b.
# The left hand side is monotone. Use a vectorized bisection.
lo,hi = np.zeros_like(y),np.full_like(y,500.)
residual = lambda p: .5*p - 1.5*G*G/np.cbrt(p) + 2*b
assert (residual(hi)>0).all()
for _ in range(100):
    mid = (lo+hi)/2
    below = residual(mid)<0
    lo,hi = np.where(below,mid,lo),np.where(below,hi,mid)
P = (lo+hi)/2
Y = G*np.cbrt(P)
Z = 2*b-G*G/np.cbrt(P)
before_wait = np.column_stack([Z,Y]) @ basis
assert np.max(np.abs(Z+V*np.hypot(Z,Y)-b))<1e-9
after = np.empty_like(front)
after[1:-1] = before_wait*(1+1/np.linalg.norm(before_wait,axis=1)[:,None])
after[[0,-1]]=np.column_stack([[-V,-V], np.sign(y[[0,-1]])*np.sqrt(1-V**2)]) @ basis
assert np.max(np.linalg.norm(after[[0,-1]]-after[[1,-2]],axis=1))<.02
print("Initial ray hits",hits,"first distance",d,"run duration",2*d)
print("Limit endpoints relative to Harry",after[[0,-1]],"separation",np.linalg.norm(after[0]-after[-1]))
ink,teal,rust,gray = "#123650","#00746e","#bc4b23","#496580"
fig,axes = plt.subplots(1,2,figsize=(8,3.95))
for ax,xy,title in zip(axes,[front,after],["A    Three possible starts on one ray","B    After the first hit and a wait"]):
    ax.set_aspect("equal",adjustable="box")
    if ax is axes[0]:
        ax.set_xlim(-6.,6.)
        ax.set_ylim(-2.5,9.5)
    else:
        ax.set_xlim(-10.3,5.7)
        ax.set_ylim(-7.3,8.7)
    ax.axis("off")
    ax.set_title(title,fontsize=11.5,fontweight="bold",color=ink,pad=4)
    ax.plot(xy[:,0],xy[:,1],color=teal,lw=2,zorder=3)
    ax.scatter(0,0,s=33,color=ink,zorder=6)
a=axes[0]
a.fill(front[:,0],front[:,1],color="#e9f5f3",zorder=0)
a.plot([0,5.8],[0,8.7],ls=(0,(4,2)),lw=1.4,color=rust,zorder=4)
a.scatter(*hits.T,s=47,c=rust,ec="white",lw=.7,zorder=5)
a.annotate("Harry",(0,0),xytext=(-34,-1),textcoords="offset points",fontsize=10,color=ink,ha="right",arrowprops=dict(arrowstyle="-",color=gray,lw=.6))
for j,(x,y_) in enumerate(hits):
    a.annotate(str(j+1),(x,y_),xytext=[(6,-16),(-18,1),(17,7)][j],textcoords="offset points",fontsize=10,color=rust,weight="bold")
a=axes[1]
a.scatter(*after[[0,-1]].T,facecolors="white",edgecolors=rust,s=53,lw=1.8,zorder=5)
a.annotate("Harry",(0,0),xytext=(0,18),ha="center",textcoords="offset points",fontsize=10,color=ink)
for j,(x,y_) in enumerate(after[[0,-1]]):
    a.annotate("end "+str(j+1),(x,y_),xytext=([(-20,20),(0,-27)][j]),ha=["right","center"][j],textcoords="offset points",fontsize=9.6,color=rust,arrowprops=dict(arrowstyle="-",color=rust,lw=.7))
fig.subplots_adjust(left=.01,right=.99,top=.88,bottom=.01,wspace=.04)
fig.savefig(out/"cut.pdf",bbox_inches="tight",pad_inches=.04)
fig.savefig(out/"cut.png",bbox_inches="tight",pad_inches=.05,dpi=135)
