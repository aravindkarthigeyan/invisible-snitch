# Round 2 · An all-speed circle deadline

**PROVED in this round.** For $0<v<1$ set
$$
 p=\left\lceil\frac1{1-v}\right\rceil,\quad V=1-\frac1p,\quad n=2p-1,\quad
 R=10^{18}p^2,\quad A=10^{21}p^2,\quad F=A^{p+3}.
$$
Then one predetermined path catches every label by
$$
 \boxed{T/d\ \le U_2(v):=\frac Vv\,3pRF .}
$$
In particular $\log(T/d)\le 2p\log p+O(p)$ as $v\uparrow1$ (the explicit expression above specifies the constants). This implies the numerical inequality in L5 by another construction. It leaves C1 open.

| Range | Best lower for $T/d$ | Best upper for $T/d$ after this round | Status |
|---|---|---|---|
| $0<v<1$ | $\max(G,E,W)$ | $U_2(v)$ | PROVED here and round 1, QUOTED $G,E$ |
| $0<v\le0.0058$ | same | $U_s(v)$ or $10.13$ if $v\le0.00006$ | QUOTED inputs, see [baseline](00-baseline.md) |
| $v\downarrow0$ | slope at least $3+4\pi+4G_{\rm Cat}$ in the liminf sense | previous row | PROVED [round 1](01b-slow.md) |

## HEURISTIC selection

| Conjecture before the proof | Chance | Reason, attempted refutation and gain |
|---|---:|---|
| A turn and a retreat at speed $V$ suffice with no last wait | 75% | The retreat has an exact logarithmic correction. A fold at an endpoint would invalidate the graph. Saves a full large scaling factor. |
| In the analytic sweep the nonlinear cost can be bounded by $100^p$ times a polynomial | 90% | The Euler polynomial supplies a factorial denominator. A top derivative on $Q$ surviving in the commutator would refute the estimate. Removes a factorial. |
| The post-turn radial function is analytic in a relative tube of order $1/p$ | 80% | The power $z^n$ costs one factor $n$. A critical value at distance $o(1/p)$ would defeat it. Saves another power in the exponent. |
| An absolute relative tube persists after the $p$-th root landing | 10% | This would suggest C1. The preimages of nonreal singularities under $x^p$ approach 1, an obstruction to this particular route. |

**Tests.** As $v\downarrow0$ the retiming factor diverges, so the slow-speed paper is essential to a useful bound there. At $v\uparrow1$ the estimates below are uniform for integer $p\ge2$. The only lower-speed reduction is time dilation. The prefix catches a single starting direction. A finite sample, a circular excursion, or a straight run along a missing limiting bearing supplies no replacement for the last stage.

## PROVED · Construction and preliminary identities

By similarity take $d=1$. Work first at target speed $V$. For original speed $v$ use $H_v(t)=d H((v/V)t/d)$ and the same rescaling on every target. This keeps the speed of the pursuer at most one. In the normalized units the path consists of the following legs.

| Leg | Motion | Time |
|---|---|---|
| 1 | Run right at speed 1 | $p$ |
| 2 | Wait | $40p/V$ |
| 3 | Run left at speed $V$ | $10p/V$ |
| 4 | Wait | $R/V$ |
| 5 | Run right at speed $V$ | $RF/(2V)$ |
| 6 | Run at speed 1 along the limiting bearing at the negative end of the arc | $pL$ with $L$ defined below |
| 7 | Sweep the graph by the specified iteration in [part B](02b-sweep.md) | at most $2p L \ell$ |

A limiting endpoint is auxiliary. The path never uses an observation. In this proof $N_h(I)$ denotes the open complex $h$-neighborhood of a real interval. Holomorphic extensions used to describe real functions have real values on their real domains.

In a straight run at signed speed $u$ write the relative vector as $(\sigma+i\eta)^2$ and its length as $\rho=\sigma^2+\eta^2$. Differentiating and multiplying by the conjugate square root gives, with $dt=2\rho\,ds$,
$$
 \sigma_s=(V-u)\sigma,\qquad \eta_s=(V+u)\eta.
$$
Conversely differentiation of the square recovers the physical equation at every nonzero position. This proves L4 including the case $u=1$. At a time of contact one stops. For $u=1$ put $E=\exp(2s)$ with $s=0$ initially, and $q=\tan^2(\theta/2)$ for bearing $\theta$ from the heading. The tangent is multiplied by $E$, and integration gives, for initial radius $P$,
$$
 \frac tP=\frac{p(1-E^{-1/p})+(p/n)q(E^{n/p}-1)}{1+q},
 \qquad
 \rho=P\frac{E^{-1/p}+q E^{n/p}}{1+q}. \tag{2.1}
$$
For $q>0$ there is a unique $E\ge1$ at every nonnegative time and no hit. The backward axis is the $q=\infty$ limit. For $q=0$ there is first contact at $pP$. At $u=V$ write $U=Vt$. The half-angle tangent is now multiplied by $D=\exp(2Vs)$, and
$$
 \frac{U(1+q)}P=\log D+\tfrac q2(D^2-1),\qquad
 \rho=P\frac{1+qD^2}{1+q}. \tag{2.2}
$$
No label at positive range can be caught on such a leg because $\dot\rho\ge0$.

### Leg 1 and the first radial graph

At $t=p$, only the label starting at $(1,0)$ has been caught. Write $x/\sqrt n$ for the signed half-angle tangent from the reversed axis, choosing the transverse orientation consistently. In (2.1) the terminal squared tangent from the original axis is $qE^2=n/x^2$. Put $z=E^{-1/p}$ so $q=n z^{2p}/x^2$. The time equation becomes
$$
 x^2+2p z^n=1.
$$
On either side $q$ runs strictly from $0$ to infinity as $|x|$ falls from 1 to 0, covering all survivors including the antipode by continuity. Their radii are
$$
 2p\,r(z)=\frac{2p z(1-z^n)}{1-2p z^n+n z^{n+1}},\qquad -1<x<1 .
$$
This is the formula in L5. The denominator decreases from 1 to $(n/(2p))(2p)^{-1/n}>0$ since its derivative is $-2pn z^{n-1}(1-z)$. The numerator of $r$ has derivative $1-2p z^n$, so $r'\ge 1-2p z^n$, and $0\le r\le1$ by the endpoint evaluations.

### Legs 2 and 3 remove the singularities of the bearing coordinate

Let $y/\sqrt n$ be the signed tangent from the leftward heading after leg 3. The pre-run radius is $2p(20+r)$. From (2.2),
$$
 \phi(y):=y e^{y^2/(2n)}
 =B(x,r):=x\exp\left(\frac{x^2}{2n}+\frac{5(1+x^2/n)}{20+r}\right),\qquad
 P_3(y)=2p(20+r)\frac{1+y^2/n}{1+x^2/n}. \tag{2.3}
$$
On the real interval $B$ is strictly increasing along the graph since $B_x\ge1$ and $B_r\,dr/dx\ge0$ on the interior. Also $|x|\le|y|\le |x|e^{1/3}$. Hence $y$ covers $(-Y,Y)$ with $1\le Y<1.4$.

We prove that $P_3$ extends holomorphically with $|P_3|\le200p$ to $N_h([-Y,Y])$, $h=10^{-12}/p$. We use a local inversion estimate. On a disc of radius $\delta$ suppose $|f'|\le M$ and at its center $|f'|\ge s>0$. On the concentric disc of radius $s\delta/(4M)$ the derivative changes by at most $s/2$ by Cauchy's estimate for $f'$. Integrating along segments gives injectivity and boundary displacement at least $s^2\delta/(8M)$. Rouché's theorem supplies an inverse on the open image disc of that radius.

*End charts.* By symmetry take $x\ge1/2$ and use $z$ as local coordinate. Put $w=2p z^n$ and $D_0=1-w+(n/(2p))zw$ for the denominator of $r$. At a real center $z_c$ with $w_c\le3/4$, $D_0\ge1/2$ since it decreases and $(3/(8p))^{1/n}\ge1/2$ (equivalently $3\cdot2^{2p-1}\ge8p$, immediate by induction). On $|z-z_c|\le\delta=1/(100p)$,
$$
 |w-w_c|\le .75(e^{.04}-1)<.031,\qquad
 |w'|\le 2(1+\lambda),\qquad \lambda=2pn z_c^{n-1}.
$$
For the first inequality maximize the binomial increment at $z_c=(3/(8p))^{1/n}$. For the second, at $z_c\ge .1$ the ratio to $\lambda$ is at most $e^{.2}$. At $z_c<.1$ use $2pn(.105)^{n-1}<1$ (decreasing from $p=2$). Thus $x=\sqrt{1-w}$ is holomorphic, $.46<|x|<1.1$, $|D_0-D_0(z_c)|<.04$ by expanding with $1-(n/(2p))z_c\in[0,1]$, and $|r|\le4$. For example $|z|\le1.005$, $|1-w/(2p)|\le1.2$. The bounds
$$
 |x'|\le 3(1+\lambda),\quad |D_0'|\le6(1+\lambda),\quad
 |r'|\le60(1+\lambda),\quad |(B(x,r))'|\le100(1+\lambda)
$$
follow by differentiation. For the quotient use $|D_0|>.46$ and numerator derivative at most $2(1+\lambda)$. For $B$ the exponential has modulus below 2, $|B_x|<4$ and $|B_r|<.07$. At the center, $-x'=\lambda/(2x)\ge\lambda/2$, $r'\ge1/4$, and $-B_r\ge 2.5/441$. Hence the lower derivative bound is $.001(1+\lambda)$. The image radius is at least $1.25\cdot10^{-11}/p$.

*Center charts.* For $|x_c|\le1/2$ use $x$ on the disc of radius $.05$, $w=1-x^2$ and $z=(w/(2p))^{1/n}$ with the positive branch. There $|w-w_c|<.053$, $|z|\le1$, $|z'|=|2xz/(nw)|<.54$. Since $D_0(x_c)\ge(n/(2p))(2p)^{-1/n}\ge.375$, its change is below $.14$ by the product rule or direct subtraction. Thus $|r|<6$, $|B|<2$. On the disc of radius $.025$ the derivative is bounded by 100 and at the center it is at least 1. This gives more than the same image radius.

On $|y|\le1.41$, $|\phi'|<3$. The two kinds of inverse therefore cover the asserted $y$-tube, and (2.3) gives the stated radius bound, using $|1+x^2/n|\ge1-1.1^2/3$ and $|1+y^2/n|<1.67$. For gluing, each inverse describes the true graph on a real neighborhood of its center by real strict monotonicity. The true graph is real analytic at every interior point by the local charts. By the real identity theorem each disc thus agrees with it on the entire real intersection with the interval. Overlapping equal-radius discs meet on a subinterval there, so the local formulas agree by analytic continuation. This step applies also to discs centered at the artificial endpoints.

The rest of the proof is in [part A, continued](02a-landing.md) and [part B](02b-sweep.md).
