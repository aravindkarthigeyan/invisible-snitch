# Round 28 · A second cancellation, in the nonlinear sweep

**PROVED.** A fixed, order-independent $C^3$ smallness condition on the transformed initial graph suffices for the exact graph sweep. It applies to the **actual** circle after the steering and part of the turn in [round 26](26-upper.md). It shortens the previous allowance of $4p b_0$ for this final part to $2p b_0$ and provides a second proof of the last nonlinear step of C1. It does not change the best established growth order of the upper bound.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$, also $\exp(C/(1-v))$ | PROVED with QUOTED input G1 in [round 21](21-lower.md), $C$ uncomputed |
| $v\uparrow1$ | $\liminf (1-v)^2T/d\ge379919/22075>17.21$ | $\exp(C/(1-v))$ | PROVED [round 27](27-lower.md), [round 26](26-upper.md) and here |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

Here $p=\lceil1/(1-v)\rceil$, $V=1-1/p$. Time and distance units are as in round 26 until dilating time by $V/v$ and both time and space by $d$.

## HEURISTIC proposals and tests

1. The nonlinear source in (18.2) admits a polynomial bound in $p$ on Lipschitz data of polynomial smallness, 85%. The true averages are correlated. Arbitrary pointwise choices of $C_0,\ldots,C_p$ are a misleading test. This would remove an exponential loss from the sufficient condition.
2. The source is uniformly bounded as $p\to\infty$ for small $C^3$ data, 45%. A fractional linear coordinate turns the high derivatives into differences. Boundary terms in the top difference or a derivative lost at zero gap would refute it. This would remove the whole smallness loss as a function of $p$ at this step.
3. The reference used in C1 already meets such a uniform criterion, 65%. High variation of its inverse slope near the origin after transforming could obstruct this. It would replace the perturbation argument with one application of the same real sweep.
4. One can spread the logarithm of the physical range enough in a single application of the pulse construction to provide a whole half-plane of analytic data at subexponential cost, 20%. Large ratios require excessive discount time and prolonged transverse growth. Success would give a subexponential upper.

These are high-speed questions, with an all-integer-order statement for the second one. Finite lists do not test the compatibility of the derivatives. At $p=2$ the source formula reduces to the one used in [round 16](16-upper.md). At vanishing transverse slope the entire source must vanish, including at the origin. Small speed uses its separate matched expansion, and a long curved approach is allowed here.

## PROVED · Results and full arguments

* [Part A](28a-uniform.md) proves the second proposal. Use $w\mapsto w/(1-z)$ to turn $wD_a$ into extraction of a single Taylor coefficient. The first $p$ nonconstant coefficients of the substituted slope are $C_j-C_{j-1}$, differences of adjacent weighted averages. The order-$p+1$ term is exactly the drift. Three spatial derivatives suffice for a summation by parts on the remaining expression. The estimates are uniform through zero range, and characteristic reconstruction gives the physical path and all exact first hits.
* [Part B](28b-reference.md) proves the third proposal. Approximate the inverse reference slope through degree two before differentiating in the gap. The approximation is controlled on a sector containing the right half-plane. The transformed graph is then small by the same fractional linear coordinate on a circle of radius $1-1/p$. A smooth cutoff for the actual error gives the hypotheses of part A on the true graph.
* **PROVED, the weaker Lipschitz version of proposal 1.** In (28.1), for $\sup|h|,\operatorname{Lip}h\le m$ and $0<w\le2$, $|d_j|\le mw/(p+1)$ by (28.2) or smoothing, and $|\partial_w d_j|\le2m$ a.e. For $k\ge2$, any coefficient of $D^k$ has bound $(mw)^k/(p+1)$ by counting at most $(p+1)^{k-1}$ terms. Its derivative has bound $2k m^k w^{k-1}$ by the same count. Use the Taylor expansion in step 4 of part A. Multiplication by $\mu$ and the two weights of $\mathcal T$ gives $|wG|\le Cp m^3 w^2$, $|\partial_w(wG)|\le Cp^2m^3 w$ for $m$ below a fixed constant. Thus $\|G\|_\infty+\operatorname{Lip}G\le Cp^2 m^3$, including the zero endpoint by continuity. Also $|U|+\operatorname{Lip}U\le Cm^2$ by the $C_0$ average. The real iteration of round 18A therefore works with initial sup and Lipschitz constants at most $c/p$ for some uncomputed absolute $c>0$. For example take $m=2c/p$ and choose $c$ making $Cp^2m^2\le .001$. The fixed-$p$ sup difference bound used for convergence is as in part A.

## Referee checks and failures

* **REFUTED as a general inference.** The nonlinear cancellation does not guarantee small input transform for every graph with small slope. The counterexample at the end of [round 18A](18a-real.md) is still valid even if its height is multiplied by an arbitrary fixed exponential decay in $p$.
* **Abandoned.** Bounding the high derivative of each average independently. The third derivative difference cannot be treated by another application of (28.2) without a fourth derivative. The exceptional coefficient in (28.5) is controlled instead by boundary averaging and summation by parts.
* **Unresolved.** An analytic neighborhood in a narrow sector around the real axis need not include the images of $|z|=1-1/p$ under $w/(1-z)$. Part B can enlarge the sector for the reference, whereas the actual incoming error has only local continuation. The current proof still uses its exponential smallness. This is the remaining cost of preparing this particular sweep.

## Ranked HEURISTIC outlook

1. $T/(dP^2)\to\infty$ for $P=1/(1-v)$, 75%. A family splitting a positive measure of double levels on one bounded quadratic scale would test this. Success improves the lower order.
2. A subexponential upper, $\log(T/d)=o(P)$, 50%. The nonlinear part no longer requires an exponentially small transformed input. An exponential lower bound would refute this.
3. C3, $T/d\ge cP^3$, 45%. A subcubic family would refute it and resolve the proposed exponent negatively.
4. A genuine polynomial path, $\log(T/d)=O(\log P)$ near one, 25%. A lower bound faster than every power would refute it and settle the first priority.
5. C2, $\log(T/d)=\Theta(P)$, 30%. The missing side is the lower. Any subexponential upper refutes it.

**Most important missing lemma.** Characterize how a continuum of nearly coincident trajectories can separate before the first of their captures. Next investigate propagation of this separation at a common scale on the lower-bound side.
