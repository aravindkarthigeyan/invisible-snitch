# Round 2 · An analytic sweep with an exponential nonlinear estimate

**PROVED, continued from [the landing](02a-landing.md).** This uses the moving graph and inverse transform of the smooth-curve manuscript and an analytic iteration inspired by the handoff. We include details to give explicit constants. The graph initially has horizontal length 1 after the stated rotation and scaling. Put $J=[0,1+r]$, $w=x-a$, $\mu=p-1$, $D_a f=\partial_x^p(w^{p-1}f)/p!$, $A_0=w\partial_x$ and
$$
 K=20p^2\,15^p,\quad m=\frac{\sqrt r}{100p\,10^p},\quad
 c=3pm^2,\quad K m^2/r\le .000045,\quad c<r/10.
$$
Here $A_0$ is an Euler operator, unrelated to the numerical constant $A$ in the prefix.

## Algebra and estimates

For any holomorphic field $h$ on $\Omega=N_b(J)$ with $a\in J$ and $\|h\|_\infty\le m'\le1/4$, use the following operators at fixed anchor $a$.
$$
 C_p=h,\qquad
 C_j(x)=(j+1)\int_0^1 t^j C_{j+1}(a+t w)\,dt \quad (0\le j<p).
$$
All averages have norm at most $m'$ by convexity. Put $M=C_0$, $q=C_1$, $Q=q-M$ and $h_*=h(a)$. Integration by parts gives $A_0 C_j=(j+1)(C_{j+1}-C_j)$. Therefore $Q=A_0 M$, $\partial_x(wM)=q$ and
$$
 D_a(wM)=h,\qquad D_a M=(h-C_{p-1})/w,\qquad
 D_a Q=h_x-p D_a M .
$$
Indeed $(A_0+1)\cdots(A_0+j)M=j!C_j$, and $p!wD_a=P(A_0)$ for $P(X)=X(X+1)\cdots(X+p-1)$ by the product rule. These identities extend across $w=0$ by removability.

Define
$$
 B=1-\frac{\sqrt{1+h_*^2}}{\sqrt{1+M^2}},\qquad
 U=-\mu B,\qquad G=\mu(D_a(BQ)-B h_x).
$$
We claim
$$
 \|U\|_\infty\le 3p\,m'^2,\qquad
 \|G\|_\infty\le K m'^3/b . \tag{2.6}
$$
At the $i$th application of $A_0$ to $M$, only $C_0,\ldots,C_{i-1}$ occur as inputs. The sum of absolute coefficients is multiplied by at most $2i$. Thus
$$
 \|A_0^i M\|\le 2^ii!\,m'\quad(i\le p),\qquad
 \|A_0^i Q\|\le 2\cdot4^i i!\,m'\quad(i<p)
$$
using $i+1\le2^i$. To bound $A_0^i B$, use the Taylor coefficients of the germ $M(a+e^\xi w)$ at $\xi=0$. Through order $p$ they are bounded coefficientwise by $m'/(1-2\xi)$. In the binomial series for $(1+M^2)^{-1/2}-1$ the absolute coefficients are majorized by substituting this last series into $(1-z^2)^{-1/2}-1$. At $\xi=1/4$ its value is at most $4m'^2$ because $(1-z^2)^{-1/2}-1\le z^2$ for real $0\le z\le1/2$. This uses only truncated Taylor coefficients of the germ, with the convergent majorant controlling the sum of powers. Multiplying by $|\sqrt{1+h_*^2}|\le \sqrt{17/16}$ gives $\|A_0^i B\|\le 5m'^2 4^i i!$ for $1\le i\le p$. At order zero $|B|\le3m'^2$ by the same binomial estimates.

With $P(X)=\sum p_k X^k$, all $p_k$ nonnegative,
$$
 G=\frac{\mu}{w}\left(\frac{[P(A_0),B]Q}{p!}-p B(h-C_{p-1})\right).
$$
In the commutator, every surviving term has at least one derivative on $B$, at most $p-1$ on $Q$. By Leibniz the norm for the $k$th power of $A_0$ is at most $10 k\,4^k k!\,m'^3$. Here is the improvement over a uniform highest-factorial bound:
$$
 \frac{\sum p_k k\,4^k k!}{p!}
 \le p\,\frac{P(4p)}{p!}
 \le p(5e)^p
 \le p\,15^p .
$$
Use $k!\le p^k$, $P(4p)\le(5p)^p$, and $p!\ge(p/e)^p$ by integrating $\log x$. Each numerator vanishes at $x=a$, and division by $w$ costs at most $1/b$ by the maximum principle on discs about $a$ and ordinary division outside them. The second term before division costs at most $6p m'^3$. This proves (2.6).

On a ball of radius $m$ the Lipschitz constants in the same sup norm are $12pm$ for $U$ and $8K m^2/b$ for $G$. For the derivative in any unit direction apply the scalar Cauchy estimate on the disc of radius $m$ at any point of the ball and use (2.6) for $2m$. Integrate on the line between the two inputs.

## The iteration specifies the path

With $i=D_0 f_0$, Cauchy's estimate on discs of radius $r$ gives
$$
 \|i\|_{N_r(J)}\le 10\eta(1+3r)^{p-1}r^{-p}\le m/2,
$$
since $\eta=m r^p/1000$ and $3pr<1/10$. Use the time-dependent tubes $\Omega_a=N_{r-ca}(J)$ and $\Omega'_a=N_{r/2-ca}(J)$, whose widths are at least $r/2$ and $r/4$. Start with $h^0=i$ and define
$$
 \partial_a h^{k+1}+U(h^k)\partial_x h^{k+1}=G(h^k),\qquad h^{k+1}(x,0)=i(x).
$$
Specifically, from $(x,a)$ solve $X'=U(h^k)(X,s)$ backward, take $i(X(0))$ and add the integral of $G(h^k)(X(s),s)$ from 0 to $a$. The averages in these coefficients always use the current anchor $s$. As long as $\|h^k\|\le m$, the speed of the characteristic is at most $c$, so its distance to $J$ at earlier $s$ is at most $\operatorname{dist}(x,J)+c(a-s)<r-cs$. This preserves a positive margin for each fixed interior starting point. Ordinary ODE existence, uniqueness and holomorphic dependence hold locally there, also seen by Picard iteration on smaller discs with uniform derivative bounds. The solution is $C^1$ in time by the characteristic equation, with continuous derivatives on compact subsets, and real on the real interval. Estimate (2.6) gives $\|h^{k+1}\|\le m/2+1.1(2K m^3/r)<m$ on the large tubes.

Let $\Delta_k$ be the supremum of $|h^{k+1}-h^k|$ over the smaller tubes and times. Characteristics also stay in these tubes going backward. The difference equation has zero initial data and the source difference plus the drift difference times a previous spatial derivative. That derivative is bounded by $2m/r$ by the gap between the two tubes. Hence
$$
 \Delta_{k+1}\le 1.1(32K m^2/r+24pm^2/r)\Delta_k<\tfrac12\Delta_k.
$$
Uniform convergence on the small tubes follows. Cauchy's formula gives locally uniform convergence of spatial derivatives of all fixed orders. The equation then gives locally uniform convergence of the time derivative, so the limit satisfies
$$
 h_a+U h_x=G,\qquad\text{equivalently}\qquad h_a=\mu D_a(BQ).
$$
The formula makes the time derivative holomorphic in space as well. Differentiating the spatial Cauchy formula in time justifies commutation with the required spatial derivatives. No bound on a derivative at a contact point has been assumed.

## Reconstruction and exact first hits

Let $g(a)=p\int_0^a h(s,s)\,ds$, $f(x,a)=g(a)+wM(x,a)$ using the limit field. Since $\partial_x f=q$ and $D_a f=h$, the initial data agree with $f_0$: at zero time $x^{p-1}(f-f_0)$ is a polynomial of degree at most $p-1$ vanishing to order at least $p$. Also
$$
 \partial_x^p\big[\partial_a(w^p M)-\mu w^{p-1} BQ\big]=0.
$$
The bracket vanishes to order at least $p-1$, so it equals $C(a)w^{p-1}$. Differentiating $w^{p-1}(f-g)$ in the anchor gives
$f_a=g'+C+\mu M+\mu BQ$. At the diagonal, the chain rule gives $f_a(a,a)=g'-h(a,a)$ and $M=h(a,a)$, $Q=0$. Thus $C=-p h(a,a)=-g'$ and
$$
 f_a=\mu M+\mu BQ .
$$
Use the path and clock
$$
 H=(pa,g(a)),\qquad
 t(a)=p\int_0^a\sqrt{1+h(s,s)^2}\,ds .
$$
Harry has speed one. From a point $x_0\in(0,1]$ solve $z'=-\mu B(z,a)$ with $z(0)=x_0$. While $z>a$, it stays in $J$ since $|z'|\le c$, $a\le1+r$ and $z\le1+c(1+r)$. Its gap $z-a$ decreases at rate at least $1-c$, so its first zero occurs by $1/(1-c)<1+r$. The target
$$
 S=(z+\mu a,f(z,a))
$$
has $S-H=(z-a)(1,M)$ and derivative in $a$ equal to $\mu(1-B)(1,M)$. In physical time this has speed $\mu/p=V$ and points exactly along $S-H$ before contact. Equality holds at the zero by continuity. Uniqueness away from the singularity identifies this with the true trajectory. The graph origin, if included, is caught at zero. The common time is at most $p(1+r)\sqrt{1+m^2}<2p$. This construction chooses a single $H$ before $x_0$.

## Deadline and checks

Restoring the graph scale, the sum of the normalized times is at most
$$
 101p+2R+RF+pL+2p\ell L\le3pRF
$$
since $1/V\le2$, $L\le1.01RF$, $\ell<10^{-8}$ and $p\ge2$. The rotations, translations, scale changes and clocks concatenate at the same physical positions. Targets continue with the same outward law at joins before their own first hit, because the right side depends continuously on position and time there. Similarity and dilation in [part A](02-upper.md) give the displayed bound. Since $3pRF=3\cdot10^{21p+81}p^{2p+9}\le(10^5p)^{7p+14}$ for $p\ge2$, L5's headline inequality follows independently of its suggested timings.

**Hostile checks.** The factorial gain concerns the nonlinear estimate only. In the initial transform a genuine $r^{-p}$ remains. A radius error small in values alone cannot be substituted for the complex extension. Leg 6 pursues a limiting endpoint even when no label occupies it. The normalized solution has positive gap before the constructed first contact, including for points arbitrarily close to the origin. No infimum over observation-based controllers is involved. I have not verified every numerical inequality in the handoff's longer eight-stage route and do not rely on that route.

## HEURISTIC ranking and next step

1. A better leading lower coefficient than 2 by a dynamic hull or backward-flow estimate (65%). Static needles obstruct a pointwise proof. A successful family with $(1-v)^2T/d\to2$ would refute this.
2. C4 for fixed $N$ (70%). One needs exact finite-dimensional interpolation even in degenerating configurations. If true this rules out a fixed finite witness to the quadratic obstruction.
3. C1 for the whole circle (65%). The nonlinear estimate here removes one obstacle. A lower bound growing faster than every $\exp(Cp)$ would kill C1.
4. C3 (50%). Turning, waiting and changing speed remain the obstacle to a universal misalignment argument. Any subcubic upper bound would disprove it.
5. C2 (35%). Inverse smoothing of order $p$ suggests an exponential scale. A polynomial algorithm or a necessary $p\log p$ in the logarithm would both refute it.

**Missing lemma.** How much radial spread or front length must be present at the first hit of an arbitrary curved path? The next round returns to the lower bound. On the upper side, proving C1 still requires a new way to deal with the actual noncircular radius errors under $z\mapsto z^p$.
