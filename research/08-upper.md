# Round 8 · An exact real-variable sweep at half speed

**PROVED.** For $0<v\le1/2$,
$$
 T(v)/d\ \le U_8(v):=\frac{11\,520\,000}{2v}.
$$
The constants are large. This improves the half-speed bound of round 2 by more than 120 decimal orders. The proof is analytic except for a finite set of **exact integer inequalities** on an algebraic arc, detailed with a short reproducible checker in [part B](08b-arc.md). No trajectories are sampled to prove capture. The inequalities are also separated from the sweep theorem to allow independent improvements.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| Circle, $0<v<1$ | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED, with QUOTED inputs in [round 7](07-lower.md) |
| Circle, $0<v\le1/2$ | same | also $U_8$, and $U_s$ below or at $.0058$, $10.13$ below or at $.00006$ | PROVED here and QUOTED small-speed inputs |
| $v=1/2$ | $D_{\rm pow}\simeq33.195803$ | $11\,520\,000$ | PROVED, lower decimal NUMERICAL |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| $v\uparrow1$ | $\liminf (1-v)^2T/d\ge1/J(1)$ | $\log(T/d)\le2p\log p+O(p)$ | PROVED [round 7](07-lower.md) and [round 2](02-upper.md) |

## HEURISTIC selection and first tests

1. At $v=1/2$ the transformed equation closes with a logarithmic cost in the initial Lipschitz constant (85%). Vanishing of differences at contact suggests this. A term involving two derivatives of the unknown after transport is removed would invalidate it. This replaces restrictive complex extension estimates.
2. A short unit-speed turn, a wait and a unit-speed retreat give a sweepable arc with total time below $10^8$ (70%). The retreat has polynomial invariants. A stationary point in the wrong coordinate, or an endpoint singularity in the initial transformed slope, could defeat the bound.
3. Straight retreat alone suffices to smooth the two singular ends at this speed (10%). A monotone analytic bearing coordinate would save two steps. The vanishing initial endpoint radius and the missing angle of a limiting point after retreat are tests. A label approaching either end has transverse invariant tending to zero, as at the antipode, which defeats the proposed single increasing coordinate.
4. The same real argument at general integer $p$ by itself proves C1 (15%). The transport term still cancels. The noncircular initial error in the monomial test of [round 4](04-upper.md) is an obstacle even in a purely real norm. The extension would remove $\log p$ from the large-speed exponent.

The first two cover an entire continuum. Checking a finite set would leave the behavior arbitrarily close to the artificial endpoint open. The velocity rescaling is valid down to any $v>0$, but deteriorates as $v\downarrow0$. The special equation has no uniformity claim as $v\uparrow1$. A single line could sweep a collinear ray, whereas on a circle one needs to control the transverse residual. No assumption about an optimal path, including circular motion or constant speed, is used.

## PROVED · Sweep lemma

Take $v=1/2$. Start at the origin of a graph $(x,f_0(x))$, $0\le x\le1$, $f_0(0)=0$, $f_0\in C^2$. Suppose
$$
 i=f_0'+\tfrac12 x f_0'',\qquad \|i\|_\infty\le.032,\quad \operatorname{Lip}i\le20 .
$$
There is a common path at unit speed catching the entire graph by time $2.1$. Here and below Lipschitz constants on a time slice use the horizontal coordinate.

Use $0\le a\le1.01$, $w=x-a\ge0$, $m=.04$, $L=100$. Extend $i$ constantly beyond 1. Put $h_*=h(a,a)$ and define
$$
 M(x,a)=2\int_0^1(1-t)h(a+tw,a)\,dt,\qquad
 q(x,a)=2\int_0^1 t h(a+tw,a)\,dt,\qquad Q=q-M,\quad D=h-q.
$$
The two averages have mass 1. Direct differentiation gives $w M_x=Q$, $w q_x=2D$. With $B=1-\sqrt{1+h_*^2}/\sqrt{1+M^2}$ and primes on $B$ denoting differentiation in $M$, set
$$
 U=-B,\qquad G=N/w,\quad
 N=(-2B+3 B' Q)D-B'Q^2+\tfrac12 B''Q^3,\qquad G(a,a)=0.
$$
For spatially Lipschitz $h$, almost everywhere on the interior,
$$
 \tfrac12\partial_x^2(w BQ)=B h_x+G . \tag{8.1}
$$
Indeed $w Q_x=2D-Q$, $w Q_{xx}=2(h_x-2D/w)-2Q_x$ and $w M_{xx}=Q_x-M_x$. Substitution into the left side gives (8.1). This eliminates the top derivative from the source of the transport equation.

Assume $\|h\|_\infty\le m$, $\operatorname{Lip}_x h\le L$, and put $E=\min(m,Lw)$. Then
$$
 |Q|\le E,\quad |D|\le2E,\quad
 |D|,|Q|,|M-h_*|\le Lw/3,\quad
 |M_x|\le L/3,\quad |Q_x|\le L,\quad |D_x|\le5L/3.
$$
For $Q$ integrate $4t-2$ against $h$ directly, or integrate by parts to use the kernel $2t(1-t)$ against $w h_x$. For $D$ and $M-h_*$ use the average distances to the endpoints. We have $|B|\le\min(m^2/2,mE)$ by rationalizing the difference of square roots, and
$$
 |B'|\le1.01m,\quad |B''|\le1.01,\quad |B'''|\le10m .
$$
These follow by differentiating, with numerators proportional to $M,1-2M^2,6M^3-9M$ respectively. Thus
$$
 |N|\le12m E^2,\quad |N_x|\le22m E L,\quad
 |G|\le12m E^2/w,\quad |G_x|\le34m L E/w,\quad |U_x|\le1.01m E/w . \tag{8.2}
$$
For the derivative of the first product, the coefficient is bounded by $5.03mE$ and its derivative by $(2(1.01)/3+1.01+3(1.01))m L$. In units of $m E L$ the other two derivatives cost at most $1.01(1/3+2)$ and $5m^2/3+3(1.01)/2$. The bounds hold a.e. and extend to difference estimates by absolute continuity, including at $w=0$ by continuity. For two input fields differing in sup norm by $\delta$, $|\Delta U|\le3m\delta$, $|\Delta G|\le100m L\delta$. In fact $M,q,h_*$ differ by at most $\delta$, $Q,D$ by $2\delta$, and $B',B''$ by at most $3\delta$ each, by their partial derivatives on the square. Subtract the products in $N$, retaining a factor $E$ from the undifferenced terms and using $E/w\le L$.

Start with $h^0=i$ and iterate
$$
 h^{k+1}_a+U(h^k)h^{k+1}_x=G(h^k),\qquad h^{k+1}(x,0)=i(x).
$$
The definition is by integration along $X'=U(h^k)$ backward from $(x,a)$ to time 0. Take $i(X(0))$ plus the integral of the source. Coefficients are continuous and uniformly spatially Lipschitz. Backward characteristics remain in the domain since $w'=U-1$ lies between $-1.001$ and $-.999$. On any such characteristic
$$
 \int E/w\,da\le m(1+\log(1.02L/m))/.999 <9m .
$$
The interval in $w$ has length at most 1.02, with maximal integral at the origin. Therefore
$$
 \|h^{k+1}\|_\infty\le.032+108m^3<m,\qquad
 \operatorname{Lip}_x h^{k+1}\le(20+306m^2 L)\exp(9.09m^2)<L .
$$
For the second estimate compare two ordered characteristics. Bound differences of coefficients by (8.2) times their distance using the **smaller** gap, since $E/w$ is decreasing. Backward Gronwall bounds the distance by the exponential times its final value. This proves the induction without presupposing a smooth solution. The same representation over a short time step gives joint Lipschitz continuity, uniformly in $k$, since $G,U$ are uniformly bounded. At points of differentiability it gives the displayed transport equation.

Differences converge by the Volterra estimate. Indeed two successive backward flows with the same terminal point differ by at most $3m e^{9.09m^2}\int_0^a\delta_k(s)\,ds$ where $\delta_k(s)=\|h^k(\cdot,s)-h^{k-1}(\cdot,s)\|_\infty$. This follows from the coefficient difference and (8.2) on the two paths, using the smaller gap (or bound $E/w\le L$ for both and take a larger exponential). To justify the stated small exponential even for different fields use $w(s)\ge.999(a-s)$ on both paths. Comparing initial and source terms gives
$$
 \delta_{k+1}(a)\le \big((20+306m^2L)3m e^{9.09m^2}+100m L\big)
 \int_0^a\delta_k(s)\,ds .
$$
Iteration gives a summable factorial series and a uniform Lipschitz limit $h$.

### Reconstructing the moving front

Define $g(a)=2\int_0^a h(s,s)\,ds$, $f(x,a)=g(a)+w M(x,a)$. The initial data agree on $[0,1]$ because $x^2 M(x,0)=2\int_0^x(x-z)i(z)\,dz=x f_0(x)$ by two integrations. Also $f_x=q$. To verify the time derivative without assuming convergence of derivatives, use the same definitions for $h^k$. For $k\ge1$, (8.1) gives
$$
 h^k_a=\tfrac12\partial_x^2(w B^k Q^k)+e_k,\qquad
 \|e_k\|_{L^\infty}\le103m L\sup_s\delta_k(s)\longrightarrow0.
$$
Differentiate $(x-a)^2M^k=2\int_a^x (x-z)h^k(z,a)\,dz$ in $a$. This is legitimate a.e. by Lipschitz continuity and Fubini. Integrating the second spatial derivative twice yields $w B^k Q^k$ because that expression and its first spatial derivative vanish at $w=0$ by the difference bounds. The moving lower limit contributes $-2w h_*^k$. After division by $w$ the result is
$$
 |f^k_a-M^k-B^k Q^k|\le w\|e_k\|_{L^\infty}.
$$
Integrate first in $a$ at fixed $x$ for almost every $x$, then use continuity to extend the integral identity in the limit to all $x$. It follows that $f_a=M+BQ$ in the interior, continuously to contact.

Use $H=(2a,g(a))$, $t=2\int_0^a\sqrt{1+h(s,s)^2}\,ds$. This gives unit speed. A label $x_0>0$ evolves by $z'=-B(z,a)$, $z(0)=x_0$, $S=(z+a,f(z,a))$. Indeed $S-H=(z-a)(1,M)$ and $S_a=(1-B)(1,M)$ so its physical speed is $1/2$ in the prescribed direction. The gap decreases at speed at least $.999$, hence has a first zero by $1.01$ and then exact equality holds by continuity. Uniqueness before contact identifies the trajectory. The origin, if occupied, is already caught. The total time is below $2.1$. This completes the sweep lemma.

The [algebraic prefix and deadline](08b-arc.md) finish the proof.
