# Round 24 · Sharp width for the straight first-contact front

**PROVED, an upper-construction result.** The normalized front at the first straight hit has a real analytic coordinate of length one with a complex neighborhood of width at least $c/\log p$, and no meromorphic coordinate of that length can have width greater than $C/\log p$. Explicit estimates are below. This is a statement about parametrizing that particular front. It gives **no** lower bound on the necessary time of a successful path. It explains one obstacle to improving (22.1) by another common change of coordinate.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$ | PROVED with QUOTED inputs [round 21](21-lower.md) |
| $v\uparrow1$ | liminf after scaling by $(1-v)^2$ above $16.04$ | $(V/v)(C\log p)^p$ | PROVED [round 23](23-lower.md), [round 22](22-upper.md) |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md), [round 16](16-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

Here $P=1/(1-v)$, $p=\lceil P\rceil$, $V=1-1/p$. The estimates of this round concern the auxiliary motion at speed parameter $V$. As before use $d=1$.

## HEURISTIC selection and attempted refutations

1. A single bounded real coordinate admits both first-stop data functions on an absolute complex tube, 20%. More changes of angle might eliminate localized singularities. An intrinsic distance growing with $p$ would refute it. This would help prove C1.
2. The length measured in available analytic radii is at least a constant times $\log p$, 80%. The initial algebraic identity has many branch values near one circle. A parametrization using poles or swapping the sign of a radius is the strongest test. This would preclude this particular route to C1.
3. A radial turn on the almost aligned graph can expand logarithmic intervals while keeping the final angle error below $\exp(-Cp)$, 40%. The range can grow faster for the longer radii under slow turning. The transverse instability of that same motion is the main test. This could bypass a width obstruction.
4. The width can be controlled in elementary coordinates without iterating angular motions, 90% as a mathematical parametrization. Realizability as a physical tangent would be a separate issue. This would check sharpness of the second claim.

For a finite list no analytic chart between labels is required. A different, curved approach to the first contact need not satisfy the same algebraic identity. The result is unaffected by uniform spatial scaling or retiming. Only large orders are tested. No conclusion is drawn from the limiting static problem.

## PROVED · Front equation and intrinsic cost

Use the straight run of [round 2](02-upper.md), $n=2p-1\ge64$ and $Z=(n+1)^{1/n}z$. Write $x$ for the signed half-angle tangent multiplied by $\sqrt n$, relative to the backward direction. Divide physical radii by $2p$. With $w=Z^n$, the formulas there are
$$
 x^2+Z^n=1,\qquad
 r=\frac{z(1-w/(n+1))}{1-w+(n/(n+1))zw}.
 \tag{24.1}
$$
Real labels fill $-1<x<1$, $0<Z\le1$. They include $x=0,Z=1$ and values $Z=1/2$ on either side. The following quantitative statement even applies to a portion joining these two levels.

Suppose real functions $x,Z$ on an interval $I$ satisfy (24.1)'s first identity and extend meromorphically to a complex disc of radius $\rho(s)>0$ at each real parameter $s$. The identity holds there by continuation. At every real point with $1/2\le Z(s)\le1$,
$$
 \frac{|Z'(s)|}{1-Z(s)+1/n}\le \frac{2\cdot10^{10}}{\rho(s)} . \tag{24.2}
$$
Consequently, if both levels $1/2,1$ occur, for measurable available radii
$$
 \int_I \frac{ds}{\rho(s)}\ \ge\ \frac{\log(1+n/2)}{2\cdot10^{10}} .
 \tag{24.3}
$$
Indeed integrate the derivative of $-\log(1-Z+1/n)$ on a subinterval between the two levels staying within those levels. No monotonicity is necessary. For a uniform tube and real interval length $\ell$ this gives $\rho\le 2\cdot10^{10}\ell/\log(1+n/2)$.

### An elementary derivative estimate for a ramified map

Here are details of (24.2) without needing any uniformization theorem. Center the disc at $s$, put $Z_c=Z(s)$, $d_c=1-Z_c+1/n$, and let
$$
 Y=(Z-Z_c)/d_c .
$$
Each finite preimage of $(\zeta-Z_c)/d_c$ for an $n$th root of unity $\zeta$ has multiplicity at least two as a preimage for $Y$. Indeed $1-Z^n$ has even zero order by the square in (24.1), and $1-z^n$ has simple roots. A constant map already satisfies the assertion.

Take $k=\lceil n d_c/10\rceil$ and the six roots $\exp(2\pi \mathrm i j k/n)$ for $0\le j\le5$. Then $5k\le n/2$ by $n\ge64$. The six corresponding values $a_j$ for $Y$ have modulus at most $1+10\pi k/(n d_c)<40$. Distinct ones are separated by at least $4k/(n d_c)\ge .4$, using $\sin t\ge 2t/\pi$ on $[0,\pi/2]$. Their chordal distances $|a-b|/\sqrt{(1+|a|^2)(1+|b|^2)}$ are greater than $1/5000$. This is a metric, as follows by stereographic projection to the sphere of radius $1/2$.

For a complex variable $w$ set
$$
 b=(1+|w|^2)^{-1},\qquad u_j=\frac{|w-a_j|^2 b}{1+|a_j|^2},\qquad
 \lambda=b\prod_j u_j^{-1/5}\exp\left(\frac1{100}\sum_j u_j^{3/5}\right).
$$
This is a positive density off the six points, smooth and nonsingular at infinity in the reciprocal chart, since $b|dw|$ is invariant under reciprocation and $u_j$ are squared chordal distances. With the ordinary real planar Laplacian, away from the six points
$$
 \Delta\log b=-4b^2,\qquad \Delta\log u_j=-4b^2,\qquad
 \Delta u_j^a=4ab^2 u_j^{a-1}\big(a-(a+1)u_j\big),\quad a=3/5.
$$
For the last identity differentiate the displayed quotient to get $|\nabla u_j|^2=4b^2u_j(1-u_j)$, then use the previous identity. It follows that
$$
 \Delta\log\lambda
 =4b^2\left(\frac15+\frac{a^2}{100}\sum u_j^{-2/5}
                 -\frac{a(a+1)}{100}\sum u_j^{3/5}\right)
 \ge .0144 b^2\sum u_j^{-2/5}.
$$
At most one $u_j$ is below $10^{-8}$ by the triangle inequality. The other five contribute at most $10^{16}$ in the product of their negative two-fifths powers, and $\exp(.12)<2$. Hence $\lambda^2\le2\cdot10^{16} b^2\sum u_j^{-2/5}$. In particular the rescaled density $\Lambda=10^{-10}\lambda$ satisfies $\Delta\log\Lambda\ge\Lambda^2$.

Pull back this density by $Y$, writing $\mu=\Lambda(Y)|Y'|$ in the ordinary chart. It extends continuously by zero at each preimage of the six values, since at a point of multiplicity $l\ge2$ the order in absolute value is $l-1-2l/5>0$. Use the reciprocal chart at poles. Away from its zeros $\Delta\log\mu\ge\mu^2$ by the chain rule and harmonicity of the log of the absolute value of a nonzero holomorphic derivative. On each concentric disc of smaller radius $R$ compare with $\sigma=2R/(R^2-|z-s|^2)$. Direct differentiation gives $\Delta\log\sigma=\sigma^2$. The ratio $\mu/\sigma$ tends to zero on the boundary. An interior maximum greater than one would give $\Delta\log(\mu/\sigma)>0$ there, a contradiction. At the center $Y=0$, either $Y'=0$ or $\lambda(0)\ge1$. We get $10^{-10}|Y'(s)|\le2/R$. Let $R\uparrow\rho(s)$, which proves (24.2).

### The same obstruction for Cartesian positions

Suppose only the two physical coordinates, divided by $2p$, have a meromorphic parametrization on a tube covering the real subarc. Call these coordinates $A,B$, measured relative to Harry with $A$ positive in the backward direction. The same bound holds. To see this, along the real arc recover
$$
 r^2=A^2+B^2,\quad x=\sqrt n\,B/(r+A),\qquad
 z=\frac{r x^2}{1-(1-x^2)/(n+1)-r n(1-x^2)/(n+1)}. \tag{24.4}
$$
The last quotient follows by solving the second formula of (24.1) linearly in $z$. It holds meromorphically through isolated zeros of its denominator. The denominator is not identically zero, by the identity at points with $x\ne0,r>0$.

On the complex tube continue the square root defining $r$ from a regular real point, first avoiding zeros and poles of its square. A change of sign by monodromy would replace $r$ by $-r$ and $x$ by $-n/x$. The continued identities would then also hold with these replacements on the real arc away from isolated exceptional points. This is impossible as $x\to0$, where $r\to1$. Indeed for the changed branch the rightmost quotient in (24.4) stays bounded, since the coefficient of the large new squared tangent in its denominator tends to $(1-n)/(n+1)\ne0$. But $1-x_{\rm new}^2=(n+1)z_{\rm new}^n$ would be unbounded. This also rules out a sign change in any one local disc connected to this real arc, by continuing the second identity along the real arc to its center label. Thus all orders in the square are even and the square root extends meromorphically. The other quantities in (24.4) and $Z$ do so as well. This proves the Cartesian version, even when the continuation has poles.

### A finite differentiability version

**PROVED.** Suppose $x,Z$ are only $C^p$ on $I$ and satisfy the real first equation of (24.1). Assume $|x|,|Z|\le1$ there and $|x^{(j)}|,|Z^{(j)}|\le j! A^j$ for $1\le j\le p$, with $A>0$. Then (24.2) still holds with $\rho=1/(128A)$. This variant is about jets of the two specified coordinates.

At each center take the two Taylor polynomials $X,Y$ of degree $p$. On the complex disc of radius $1/(2A)$ their moduli are at most 2. The polynomial $E=X^2+Y^n-1$ has a zero of order at least $p+1$ by the real identity. By dividing it by the corresponding power and using the maximum principle, its modulus on the disc of radius $1/(128A)$ is at most $(5+2^n)64^{-p-1}<1/2$. Thus $X/(1+E)^{1/2},Y/(1+E)^{1/n}$ are holomorphic on this smaller disc, taking the roots normalized at 1. They satisfy the exact first equation, with unchanged center values and first derivatives. Apply the derivative estimate just proved. Integration as before gives $128 A\ell\ge \log(1+n/2)/(2\cdot10^{10})$ when both levels occur. The prefactor in the derivative hypotheses is important. No such conclusion for arbitrary exponentially growing derivative prefactors is claimed.

## PROVED · An explicit chart at the matching scale

Take the real parameter $u$ on $[-b_*,b_*]$ with $b_*=\operatorname{arsinh}\sqrt n$. Define
$$
 Z=1-\sinh^2 u/n,\qquad w=Z^n,\qquad x=\sqrt{1-w}
$$
where the square root is chosen odd and positive on the positive axis. Then $Z$ goes from zero to one and back, and $x$ goes from $-1$ to 1. Thus this covers the entire front including limiting endpoints. It is regular in the coordinates $(Z,x)$, since $Z'$ vanishes only at zero where $x'(0)=1$. We show that these data and the normalized Cartesian positions extend holomorphically and boundedly to the entire rectangle $|\operatorname{Re}u|<b_*+.01,\ |\operatorname{Im}u|<.01$.

Write $u=\xi+\mathrm i\eta$, $a=\sinh^2\xi$, $z_0=\sinh^2 u$. Then
$$
 |z_0|=a+\sin^2\eta,\qquad
 \operatorname{Re}z_0=a-(1+2a)\sin^2\eta .
$$
If $|\xi|<.02$ then $|z_0|<.001$, $|w-1|\le e^{.001}-1<.002$. The expansion of $(1-z_0/n)^n$ has linear term $-z_0$ and higher terms bounded in sum by $|z_0|^2$ there. Hence the only zero of $1-w$ in this part is at $u=0$, of order two.

Otherwise $a\ge.0004$, $a\le1.03 n$ by the addition formula for $\sinh$ at $b_*+.01$, and
$$
 |z_0|\le1.25a,\qquad \operatorname{Re}z_0\ge .74a.
$$
When $a\le n/2$ these bounds give $2\operatorname{Re}z_0-|z_0|^2/n\ge .4a$. When $a\ge n/2$ use the stronger $|z_0|\le1.001a$ to get the same conclusion. Thus $|Z|^2\le1-.4a/n$ and $|w|\le e^{-a/5}$. There are no further zeros of $1-w$. Factoring out $u^2$ now gives the stated holomorphic square root on the rectangle, with $|x|\le2$.

The denominator defining $r$ is $1-(1-\alpha Z)w$, where $\alpha=n(n+1)^{-1-1/n}$ and $1-\alpha\le(1+\log(n+1))/n$. In the small part $|(1-\alpha Z)w|<.1$ using $n\ge64$. In the remaining part the bound is
$$
 \left(\frac{1+\log(n+1)}{n}+\frac{1.25a}{n}\right)e^{-a/5}<.2 ,
$$
using $a e^{-a/5}\le5$. Hence $|r|\le 2$, and the Cartesian coordinates
$$
 A=r\,\frac{1-x^2/n}{1+x^2/n},\qquad B=r\,\frac{2x/\sqrt n}{1+x^2/n}
$$
are holomorphic and bounded by 3. On unit real length this gives tube width at least $.01/(2b_*)$, of order $1/\log p$. This is a parametrization by a mathematical variable. The physical controls attaining that order of available width for the transported arc were constructed in [round 22](22-upper.md).

## Failures, scope and ranking

* **REFUTED.** A real interval of bounded length with a uniform meromorphic tube for the full straight first-contact data would contradict (24.3). Even allowing poles or using Cartesian coordinates fails.
* **CONDITIONAL.** Any method transporting a common meromorphic coordinate through the initial and final curves incurs this width cost for the initial data. A holomorphic terminal graph alone need not extend the initial data by the inverse path on the same complex tube. Also the large-order sweep inequality is sufficient, with no necessity claim. Consequently (24.3) neither refutes C1 nor proves exponential growth.
* **Abandoned for this round.** Amplifying the ratio of ranges by an almost radial turn across many scales. The backward image of a desired aligned family can have a singularity near a limiting trajectory separating those scales. A real estimate of the range derivative alone cannot control the transverse miss.

**HEURISTIC ranking.**

1. $T/(dP^2)\to\infty$, 70%. The two limiting occurrences of a high arc must ultimately be assigned separate times. A quadratic strategy refutes it.
2. C1, $\log(T/d)=O(P)$, 55%. The present obstacle pertains to one coordinate. A change of opening or a method that only requires weaker control of the terminal curve could suffice. An unavoidable superexponential time refutes it.
3. Straight first hits force $T_{\rm path}/d\ge cP^{2+\delta}$ for some $\delta>0$, 45%. Analytic propagation across later scales could be less costly than the uniform-tube estimate of round 5. A nearly quadratic construction with this prefix refutes it.
4. C3, $T/d\ge cP^3$, 40%. A proof would need to handle growing range budgets. A subcubic construction refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 30%. A polynomial construction or a superexponential obstruction would refute it.

**Most important missing lemma.** Control the complexity of a backward map when the terminal range has grown through many scales. Next, test whether nonexpansion can give propagation in logarithmic distance along those scales.
