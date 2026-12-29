# Round 18A · Real sweeps with a gap, for all integer orders

**PROVED.** There is an absolute $C_0>1$ with the following property. For $p\ge2$ integral, speed $V=1-1/p$ and $f_0\in C^{p+1}([0,2])$ with $f_0(0)=0$, put
$$
 i(x)=\frac1{p!}\partial_x^p(x^{p-1}f_0(x)).
$$
If $\|i\|_\infty+\operatorname{Lip} i\le C_0^{-p}$, one unit-speed path starting at the origin catches the entire graph over $[0,1]$ in time at most $2p$. We may restrict the real graph to any subset, even one at positive distance from the origin. The constant is absolute and not computed.

This is a version of the [analytic sweep](02b-sweep.md) with real data. We retain its definitions of $w=x-a,\mu=p-1,C_j,M,q,Q,h_*,A_0=w\partial_x,D_a,P,U,B,G$ and its algebra. To recall the equations,
$$
\begin{split}
 C_p&=h,\qquad C_j(x,a)=(j+1)\int_0^1 t^j C_{j+1}(a+tw,a)\,dt,\\
 M&=C_0,\quad q=C_1,\quad Q=q-M,\quad h_*=h(a,a),\qquad
 B=1-\sqrt{1+h_*^2}/\sqrt{1+M^2},\\
 U&=-\mu B,\qquad
 G=\mu(D_a(BQ)-B h_x)=R/w,\\
 R&=\mu\left(\frac{[P(A_0),B]Q}{p!}-p B(h-C_{p-1})\right),\\
 P(X)&=X(X+1)\cdots(X+p-1),\qquad D_a b=\partial_x^p(w^{p-1}b)/p!.
\end{split} \tag{18.2}
$$
Here the bracket is the operator commutator with multiplication by $B$. Work on $0\le a\le1.1,\ x\ge a$. Use $i$ on $[0,2]$ extended constantly after 2.

## A uniform nonlinear estimate

Treat $R$ as a function of the vector $Z=(h_*,C_0,\ldots,C_p)$ with the maximum norm. This is legitimate since $A_0C_j=(j+1)(C_{j+1}-C_j)$ for $j<p$. In the commutator only derivatives of $M$ through order $p$ and of $Q$ through order $p-1$ occur. On the complex polydisc $\|Z\|<1/4$ the norm estimate in (2.6) **before** division by $w$ gives
$$
 |R(Z)|\le 20p^2\,15^p\|Z\|^3.
$$
To make the independence of the variables explicit, on polynomials in the $C_j$ use the derivation $A_0$ just described. The $\ell^1$ coefficient sums for $A_0^jM$ and $A_0^jQ$ are at most $2^j j!$ and $2\cdot4^j j!$ in the indicated ranges. The Taylor majorant for the derivative of $B$ from round 2 applies to this derivation, by the product rule and the convergent binomial series. Thus the bound uses no relation such as positivity of averages between the variables in the polydisc.

Crucially, at every constant vector $Z_c$ in this polydisc,
$$
 R(Z_c)=0,\qquad DR(Z_c)=0.
$$
In each commutator product a positive derivative of $B$ and a derivative of $Q$ (possibly of order zero) vanish there. In the remaining term both $B$ and $h-C_{p-1}$ vanish. Two directional Cauchy estimates on the polydisc of radius $3m$, $0<m\le1/20$, give for $\|Z\|\le m$
$$
 \|D^2R\|\le C^p m,\qquad
 |U|\le C^p m^2,\qquad \|DU\|\le C^p m.
$$
One can restrict to $Z+z_1H_1+z_2H_2$ with the $H_i$ of norm one and $|z_i|\le m$, so these estimates do not lose a factorial in the number of coordinates. Throughout $C$ can increase by absolute factors.

Suppose $\|h\|_\infty,\operatorname{Lip}_x h\le m$. Then $\|Z-Z_{h_*}\|\le m\min(w,2)$ by the averages, and $\|\partial_x Z\|\le m$ almost everywhere. Taylor's formula gives
$$
 |R|\le C^p m^3\min(w,2)^2,\qquad
 \|DR\|\le C^p m^2\min(w,2).
$$
Consequently, defining $G=0$ on the diagonal,
$$
 \|G\|_\infty+\operatorname{Lip}_xG\le C^p m^3,\qquad
 \|U\|_\infty+\operatorname{Lip}_xU\le C^p m^2. \tag{18.3}
$$
For two such inputs with sup distance $\delta$ on a time slice, their outputs $G,U$ differ by at most $C^p m^2\delta,C^p m\delta$, respectively. Use the derivative bounds on the segment of inputs before dividing by $w$. These estimates include the boundary by continuity.

## Existence and reconstruction

Set $m=2C_0^{-p}$, with $C_0$ large enough that $m\le1/20$ and all the constants $C^p m^2$ in (18.3) are at most $.01$. Starting with $h^0=i$, solve
$$
 h^{k+1}_a+U(h^k)h_x^{k+1}=G(h^k),\qquad h^{k+1}(x,0)=i(x)
$$
by the backward characteristic formula of [round 8](08-upper.md). Characteristics stay in $x\ge a$ going backward because $w'\le-.99$. The norm of each new field is at most $m/2+.011m$, and its spatial Lipschitz constant is at most $(m/2+.011m)e^{.011}$ by comparing two such characteristics. These bounds close the induction. The representation between successive time slices also gives uniform joint Lipschitz bounds, using horizontal velocity at most $.01$. For example to compare the same $x$ at two admissible times, flow backward from the later one and use the earlier slice's spatial bound. Any two points of the domain can be compared via time and space segments in the domain.

For the differences of two consecutive iterates the characteristic comparison and the two input-difference estimates give
$$
 \delta_{k+1}(a)\le C_p\int_0^a\delta_k(s)\,ds
$$
with a finite constant depending only on $p$. Indeed the two backward paths from one point differ by at most $e^{.011} C^p m\int_0^a\delta_k(s)\,ds$, and the spatial Lipschitz constants in the initial data and source terms are bounded. Iteration gives uniform convergence by the exponential series. The limiting $h$ satisfies the characteristic integral identity with its own coefficients by uniform convergence of the coefficients and flows. It is jointly Lipschitz and satisfies $h_a+U h_x=G$ almost everywhere by differentiability almost everywhere and differentiation along the characteristic at each interior point of differentiability.

To justify the algebra at this regularity, on each fixed time slice and $w>0$ the successive integrations defining $C_j$ give the derivative identities in (18.2) almost everywhere, with the penultimate derivatives locally absolutely continuous. More explicitly $A_0^k M$ for $k\le p$ and $A_0^kQ$ for $k<p$ are linear combinations of Lipschitz functions. One additional derivative of each is allowed a.e. At $w=0$, $A_0^k(BQ)=O_p(w^2)$ for $0\le k<p$, since both factors and their required Euler derivatives vanish at least linearly. Hence the ordinary derivatives through order $p-1$ of $w^{p-1}BQ$ tend to zero there, by expressing $w^j\partial_x^j$ as a falling factorial of $A_0$. Its $p$th derivative is essentially bounded locally up to zero by (18.2), (18.3) and the bound on $h_x$. Thus integration from the diagonal is valid, including the vanishing boundary terms.

Write $g(a)=p\int_0^a h(s,s)\,ds$, $f=g+wM$. We have $f_x=q$ and
$$
 w^p M=p\int_a^x(x-z)^{p-1}h(z,a)\,dz .
$$
The identity follows by integrating the averages successively or by $D_a(wM)=h$ and the zero derivatives at $a$. The latter derivatives follow directly from the bounded Euler derivatives of $M$. The initial graph agrees on $[0,2]$ by the same formula for $i$. Differentiating the integral with respect to $a$ almost everywhere, substituting $h_a=\mu D_a(BQ)$ and integrating $p$ times gives
$$
 \partial_a(w^p M)=-p w^{p-1}h_*+\mu w^{p-1} BQ,\qquad
 f_a=\mu M+\mu BQ.
$$
Fubini's theorem first gives this in the interior a.e. The right side of the last equation is continuous. Integrate in $a$ for almost all fixed $x$ and pass to every $x$ by continuity, so that the ordinary time derivative there is the stated one. Thus no a.e. identity needs to be evaluated on an exceptional target characteristic.

Now take $H=(pa,g(a))$ in the clock $t'=p\sqrt{1+h_*^2}$. For $0<x_0\le1$, solve $z'=U(z,a), z(0)=x_0$ while $z>a$. The target $(z+\mu a,f(z,a))$ has relative vector $(z-a)(1,M)$ and derivative $\mu(1-B)(1,M)$ in $a$. The gap decreases at rate at least $.99$, so there is exact first contact by $a=1/.99<1.1$. This is the correct trajectory by uniqueness away from the diagonal and continuity there. The initial zero is already caught. The clock gives the asserted time and speed.

## Extending across an empty interval

**PROVED.** Suppose a real graph is needed only on $J=[b,1]$ with $1/2\le b<1$ and $0<\rho<1/100$. Suppose its height on $J$ is the sum of two functions. The first is holomorphic on discs of radius $\rho$ around every center of $[b-2\rho,1+2\rho]$ with bound $D$. The second has the corresponding property with radius $r\le\rho$, interval $[b-2r,1+2r]$ and bound $E$. Then a sufficient condition for the real sweep is
$$
 D(C_1/\rho)^{p+1}+E(C_1/r)^{p+1}\le C_0^{-p} \tag{18.4}
$$
for some absolute $C_1$. This uses only real derivative control after the extension.

Indeed take the indicator of $[b-\rho,1+\rho]$ convolved with $p+3$ uniform probability densities on $[-\rho/(2(p+3)),\rho/(2(p+3))]$. It is one on $J$, vanishes outside $[b-2\rho,1+2\rho]$ and has continuous derivatives through order $p+1$ bounded by $( (2p+6)/\rho)^j$ in order $j$. Differentiate distinct factors as signed measures of variation $(2p+6)/\rho$, leaving at least two density factors. Multiply the first height by this cutoff, extending by zero. Make a separate cutoff for the second height using its own smaller radius. By Cauchy estimates and Leibniz, the part with size $D$ has derivatives in order $j\le p+1$ bounded by $D(Cp/\rho)^j$. The same proof gives $E(Cp/r)^j$ for the other part. Multiplication by $x^{p-1}$ on $[0,2]$ adds at most a factor $2^p$ and an absolute factor in $C$. Dividing the derivatives of order $p,p+1$ by $p!\ge(p/e)^p$ proves (18.4) upon increasing $C_1$. The cutoff is used only in evacuated regions of the graph. No actual target is moved or discarded.

**REFUTED, an integrated shortcut.** A small integral of the absolute transverse slope alone is insufficient to make this transform small even in $L^1$. For $f=x^p/(2-x^p)$ on $[0,1]$ that integral is 1. Every term of the expansion has nonnegative transform, and the $j=p$ term gives
$$
 \int_0^1|D_0 f|\,dx\ge \frac{(p/2)^p}{p^2}
$$
by the monomial estimate of [round 4](04-upper.md). Even an exponential multiplier $e^{-Cp}$ on $f$ leaves this obstruction. This is a test of one sweep method only.
