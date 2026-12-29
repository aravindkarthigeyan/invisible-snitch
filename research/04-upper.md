# Round 4 · Uniform finite configurations, including collisions of labels

**PROVED.** For each positive integer $N$ there is a finite $C(N)$ such that for **every** list of $N$ points on the radius-$d$ circle and every $0<v<1$, one predetermined path catches the list by
$$
 \boxed{T_N \le C(N)d/(1-v).}
$$
The constant is independent even of the minimum angular spacing. It is **not computed**. This settles C4, including its uniform version. One label gives the matching lower order $d/(1-v)$ for this finite problem. No bound uniform in $N$ follows.

| Range | Lower | Upper | Status |
|---|---|---|---|
| Circle, $0<v<1$ | $\max(W,D_3,D_R)$ | $U_2$ | PROVED, quoted growth inputs in [round 3](03-lower.md) |
| Circle, $0<v\le0.0058$ | same | $U_s$ and $10.13$ when $v\le0.00006$ | QUOTED upper inputs in [baseline](00-baseline.md) |
| Circle, $v\uparrow1$ | liminf of $(1-v)^2T/d$ at least $2b(1)/(1+\log(b(1)/c(1)))$ | $\log(T/d)\le 2p\log p+O(p)$ | PROVED |
| Circle, $v\downarrow0$ | liminf slope $\ge3+4\pi+4G_{\rm Cat}$ | as above | PROVED lower |
| $N$ points, $0<v<1$ | $1/(1-v)$ | $\min(C(N)/(1-v),U_2,(V/v)p((2p)^N-1)/(2p-1))$ | PROVED new first term, QUOTED last term, units $T_N/d$ |

## HEURISTIC selection and attempted refutations

1. **C1 from the initial transform on the whole landed graph** (20% by this method). On an exact circular arc, monomial cost is exponential. A noncircular profile with a nearby pole threatens a factor $p^p$. Would remove $\log p$ in the exponent.
2. **Fixed distinct labels can be aligned at equal speed** (75%). One can follow one label while the others escape. A persistent transverse obstruction for three labels would kill it. Would show no fixed list witnesses the circle lower bound.
3. **Three labels admit a uniform constant** (60%). As labels merge one has to align a tangent and cancel curvature. A curvature sign invariant would obstruct this route. This would also eliminate triples chosen separately for each speed.
4. **Uniform C4 for arbitrary $N$** (40%). Higher derivatives are triangular in a moving tangent frame. A one-sided obstruction at any finite derivative order or a failure to align multiple groups simultaneously would defeat this approach. This targets all fixed-size possible witnesses.

**Tests and selection.** With two labels the time scale is compatible with the separation bound. A static straight chase fails for general triples. A full circle at equal speed cannot be put on a ray in bounded time by winding. Thus one must keep all finite-set quantifiers. Small speeds are handled separately. The first test below blocks a naive C1 argument. I pursued the remaining three together.

## PROVED · Test of the monomial idea, L6

For positive integers $m,p$,
$$
 \frac1{p!}\frac{d^p}{dx^p}(x^{p-1}x^m)=\binom{p+m-1}{p}x^{m-1}.
$$
This follows by the power rule. At $m=2p$ the coefficient is $(2/3)\binom{3p}{p}$. Using the binomial distribution on $3p$ trials with success probability $1/3$, the mass at $p$ is largest (take successive ratios), hence between $1/(3p+1)$ and 1. This proves the $p$-th root limit $27/4$ with explicit bounds. For the exactly circular landing the first correction has this degree. Indeed putting $\chi=0$ in [(2.5)](02a-landing.md) gives $\theta=(n+1)\lambda^n/(1-(n+1)\lambda^n)$ with $\lambda=\Lambda z$, and the perpendicular coordinate has a simple zero in $\theta$ times $\lambda$. The longitudinal coordinate has nonzero derivative in $\lambda$. Thus the perpendicular graph begins at degree $n+1=2p$.

**REFUTED, as a general estimate on residuals.** Even a function uniformly analytic and bounded a fixed distance from $[0,1]$ in the incoming variable need not have exponential transform cost after composition with $x^p$. Take $f(x)=x^p/(2-x^p)=\sum_{j\ge1}2^{-j}x^{pj}$. At $x=1$ its transform is at least the $j=p$ contribution, which is at least $2^{-p}(p^2)^p/p!\ge(p/2)^p$. The expansion can be differentiated at 1 for each $p$. This example concerns a general estimate, not an obstruction to all paths. In particular it does not disprove C1. I set that method aside and switched to the finite-label problem.

## PROVED · Reduction to a bounded equal-speed preparation

Work first with $d=1$ and let **both** speed limits equal one, with each target moving at exactly one. No target starting away from Harry can meet him, since its range is nondecreasing. We will show that a list of $N$ directions can be put on one positive ray from Harry by a preparation of time at most $A_N<\infty$, uniformly in the list. The ray can depend on the list. Everything below is open-loop. Reference labels and all variations of them are determined by their known initial data, never by observations.

For $v\ge1/2$ retime this preparation by the factor $1/v$ and scale lengths and times by $d$. Harry's speed in the preparation is at most $v$. Every final range is at most $(1+2A_N)d$. Run at speed one along the ray. Until contact each target stays on the ray with relative speed $-(1-v)$ along it, so every hit is exact. This gives $(1+3A_N)d/(1-v)$ since $(1-v)/v\le1$. For $v<1/2$ simply visit the remaining labels one at a time by straight chases. From time $t$ a range is at most $d+(1+v)t$. The next hit occurs by $(d+2t)/(1-v)$. Skipping labels already hit, iteration gives $d(4^N-1)/(3(1-v))$. Thus one may take
$$
 C(N)=\max(1+3A_N,(4^N-1)/3).
$$

The proof of the preparation uses finite derivatives at repeated nodes. A jet of order $j$ here just means the values of a smooth function and its derivatives through order $j$ at a specified parameter. A curve is aligned to order $j$ if it is on the desired positive ray at the node and the transverse component vanishes there through derivative $j$. Equivalently the angle from the ray has zero jet. The first nonzero derivative of a regular curve aligned through order 1 is along the ray, so range is then a good local coordinate. All equal-speed solution maps are smooth diffeomorphisms onto their images locally at each nonzero starting vector. This follows from uniqueness and smooth dependence for the position equation off zero, also backward along a fixed compact trajectory. These facts hold for piecewise smooth controls. They preserve regularity and all finite orders of contact of two curves.

The proof is split into [single-node alignment](04a-jets.md) and [joining nodes and compactness](04b-joining.md). The first part works for every regular smooth initial germ. The second allows any finite multiplicities at distinct nodes. Neither step requires a whole continuum of aligned directions.
