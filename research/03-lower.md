# Round 3 · Ordered pairs and the closed front

Bounds in the table are for $T/d$. See [baseline](00-baseline.md), [round 1](01-lower.md) and [round 2](02-upper.md) for earlier notation.

| Range | Best lower after this round | Best upper | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R)$ | $U_2(v)$ | PROVED, using the QUOTED growth estimates below |
| $0<v\le0.0058$ | same | $U_s(v)$, also $10.13$ for $v\le0.00006$ | PROVED lower, QUOTED upper inputs |
| $v=1/2$ | $D_3\simeq29.7923$ | $U_2$ | NUMERICAL evaluation of PROVED formulas |
| $v\uparrow1$ | $\liminf (1-v)^2 T/d\ge 2b(1)/(1+\log(b(1)/c(1)))\simeq6.47277$ | $\log(T/d)\le2p\log p+O(p)$ | PROVED, decimal NUMERICAL |
| $v\downarrow0$ | liminf slope at least $3+4\pi+4G_{\rm Cat}$ | small-speed row | PROVED in [round 1](01b-slow.md) |

## HEURISTIC selection before the proof

| Conjecture | Chance | Reason, test and gain |
|---|---:|---|
| A signed radial difference improves the two-point cost in the prescribed capture order | 85% | The normalized difference must end at $+1$. A counterexample would be a faster turn of that variable than allowed by the transverse speed. Gives a strict gain over E2. |
| Any chronological tour covering a Jordan curve pays an additional chord between its endpoints | 80% | Generic projections should count crossings with the right parity. A fractal hit set escaping this count would defeat the argument. Would allow telescoping the two-point gain. |
| Bounding the maximal range in the hull proof raises its leading coefficient again | 55% | A nearly minimal hull growth rate requires a large radius, itself expensive in capture order. A budget that leaves the radius unrestricted at equality would defeat it. |
| Every successful quadratic-time path has a long interval of nearly radial alignment among the distant labels | 60% | The accounting identity limits steering energy. Rapid changes on all the relevant scales could defeat this. A contradiction from alignment could rule out quadratic time. |

**Tests.** With two or three labels the signed differential estimate survives but the parity argument needs a whole loop. A wait creates no orientation improvement by steering. A straight chase of a nearer label on the same ray with a farther one behind it in chronological order attains the ordinary chord cost. Reversing which is caught first makes the new penalty large. A circular or oscillating pursuer still has speed at most one a.e. At $v=0$ the pair weight tends uniformly to 1. At $v=1$ it stays bounded, so this mechanism alone should only change the coefficient. I chose the first three conjectures together.

## PROVED · The ordered-pair inequality

Write $u=H'$. Fix two labels with hits $\tau_i<\tau_j$ and look before $\tau_i$. Use
$$
 \rho_i=|S_i-H|,\quad e_i=(S_i-H)/\rho_i,\quad D=|S_j-S_i|,\qquad
 q=\frac{\rho_j-\rho_i}D,\qquad \lambda=\frac{\rho_i+\rho_j}{2\rho_i\rho_j}.
$$
By noncontraction $D$ is bounded below by its strictly positive initial value. In particular $q\in[-1,1]$ is absolutely continuous up to the earlier hit. Define
$$
 s(x)=\sqrt{1-x^2},\qquad
 a(x)=\frac{v s(x)}{1-vx s(x)},\qquad
 f(x)=\exp\left(\int_x^1 a(y)\,dy\right).
$$
The denominator is at least $1/2$, including at parameter $v=1$. Then
$$
 \boxed{\quad D(t) f(q(t))\le (1-v)(\tau_j-\tau_i).\quad} \tag{3.1}
$$

**Proof.** The Euclidean identity $D^2(1-q^2)=\rho_i\rho_j |e_j-e_i|^2$ and the derivative of $D^2$ give
$$
 \frac{D'}D=v\lambda(1-q^2),\qquad
 q'=-\frac{u\cdot(e_j-e_i)}D-qv\lambda(1-q^2)
 \le \lambda s(q)(1-vq s(q)).
$$
Indeed $1/\sqrt{\rho_i\rho_j}\le\lambda$. Hence $(D f(q))'=D f(q)(D'/D-a(q)q')\ge0$ a.e. The function $f$ has a $C^1$ extension by constants at the two ends. The differential inequality holds on each compact pre-contact interval. At $\tau_i$, continuity gives $q=1$ and $D=\rho_j(\tau_i)>0$. Now apply the closing bound from [round 1](01-lower.md). This proves (3.1), including the limit at the earlier hit. No heading is assigned to the captured label there.

### Two minorants

All of the following definitions also make sense for $v=1$ as evaluations of functions, without asserting capture at equal speed. Write $F=f(-1)$ and let $m\in(0,1)$ be the unique solution of
$$
 f(m)-(1+m)f'(m)=F.
$$
Define
$$
 k=-f'(m),\qquad c=c(v)=F-k,\qquad b=b(v)=(1+F)/2.
$$
Then $1<c<b$, $0<k<c$, and
$$
 f(x)\ \ge\ c-kx,\qquad
 f(x)\ \ge\ b|x|-(b-1)x . \tag{3.2}
$$

Indeed $f'=-af$, and direct differentiation gives
$f''=vx f/(s(x)(1-vx s(x))^2)$ on $(-1,1)$. Thus $f$ is strictly concave on the negative side and strictly convex on the positive side. The function $f(x)-(1+x)f'(x)$ decreases strictly on $[0,1]$ from a value greater than $F$ by strict concavity on $[-1,0]$, to 1. The tangent at $m$ passes through $(-1,F)$ and lies below the whole graph by convexity on $[0,1]$ and concavity on $[-1,0]$. Also $c=f(m)+mk>1$, $k/c=vs(m)<1$. Evaluating the tangent strictly below $f(1)$ gives $2c-F<1$. For the second inequality use $f(x)\ge1\ge x$ for $x\ge0$, and the chord on $[-1,0]$ for $x<0$.

The definitions are continuous for $0<v\le1$ by uniform continuity of the integrand and uniqueness of the interior solution (take subsequential limits). As $v\downarrow0$, $1<c<b\to1$. For evaluations set $\theta=\arccos x$ and substitute $y=\cos z$ to get
$$
 \log f(x)=\int_0^\theta\frac{v\sin^2 z}{1-v\sin z\cos z}\,dz .
$$
Splitting $\sin^2 z=(1-\cos 2z)/2$ makes the second term $(1/2)\log(1-vx s(x))$. The first term is $(v/2)$ times the integral of $1/(1-v\sin z\cos z)$, evaluated with $\tan z$ on either side of $\pi/2$. In particular
$$
 F=\exp(\pi v/\sqrt{4-v^2}),\qquad f(0)=e^{C_*}.
$$
Thus the pair cost at equal radii contains the original initial factor of L1.

## PROVED · Chronological interpolation and parity

Fix a successful path, a deadline $T$, and any $t$ before its first hit $t_*$. The minimum hit time exists by lower semicontinuity on the compact circle. Write $t^*$ for the supremum. The locus $\Gamma=\{S_\alpha(t)\}$ is a simple closed $C^1$ curve by smooth dependence and noncontraction. Let $L$ be its length and $R,r$ the largest and smallest distances from $H(t)$ to points of $\Gamma$. Set $Z=(1-v)(T-t_*)$. I claim
$$
 \boxed{\qquad Z\ge c L,\qquad Z\ge 2b(R-r).\qquad} \tag{3.3}
$$

Map each actual hit time to the corresponding position at time $t$. By (3.1) and $f\ge1$ this map is $(1-v)$-Lipschitz. Extend first by continuity to the closure of its domain, then linearly on the open gaps in $[t_*,t^*]$, obtaining a Lipschitz path $C$ with endpoints $A,B$ covering $\Gamma$. Denote by $h$ the distance to $H(t)$ on this path. The function $h$ need not be affine on gaps, so for the second inequality use instead $\tilde h$ equal to $h$ on the closed time set and **linearly interpolated** across gaps. For any finite increasing list of actual times, sum (3.1) with the respective minorants (3.2). Pass to the closure by continuity and take suprema over partitions. This gives
$$
 Z\ge c\,\mathrm{length}(C)-k(h(B)-h(A)),\quad
 Z\ge b\,\mathrm{Var}(\tilde h)-(b-1)(h(B)-h(A)),
$$
where $h(A),h(B)$ denote endpoint radii. For each supremum, a finite partition using points of gaps can be refined by inserting their gap endpoints. Interior nodes can then be removed without loss by linearity. This explains why arbitrary jumps in capture order are harmless.

**Crossing lemma.** A rectifiable continuous path covering a simple closed $C^1$ curve has length at least the curve length plus the distance between its own endpoints. Also $\mathrm{Var}(\tilde h)\ge 2(R-r)+|h(B)-h(A)|$.

Here are details for both statements. For a continuous real function on a compact interval, total variation equals the integral over real levels of the number of distinct preimages, allowing infinity. To see this, take nested dyadic partitions. Except for countably many node values, polygonal crossing counts at each level increase under refinement. Exclude also the two endpoint values and all local extremum values, a countable set since each interior extremum is an extremum on a closed interval with rational endpoints. Each preimage of any remaining level has points strictly above and strictly below arbitrarily near it. For any finite number of preimages choose disjoint neighborhoods. For a fine enough partition each contains a crossing. Conversely every polygonal crossing requires a distinct actual preimage. Integration of the polygonal counts gives sums of absolute increments, which tend to variation by uniform continuity and approximation of each fixed finite partition. This proves the assertion by monotone convergence. Moreover, for each nonexcluded level the polygonal counts are odd exactly when the endpoint values straddle it.

Apply this to projection in a fixed unit direction $n$ of both $C$ and a one-lap parametrization of $\Gamma$. For almost every level the second count is even or infinite, and the first is at least as large by injectivity of the circle and coverage. The parity rule adds one whenever the projections of $A,B$ straddle the level. Hence the projected variation of $C$ is at least the projected variation of $\Gamma$ plus $|n\cdot(B-A)|$. Integrate the direction angle from 0 to $\pi$. Each integrated variation is twice the length by applying $\int_0^\pi|n\cdot x|\,d\theta=2|x|$ first to dyadic polygons, then monotone convergence. For $\tilde h$, every strictly intermediate radius is attained by at least two distinct labels on the circle, hence at two distinct times. The identical real-variable argument gives the second assertion, including the trivial constant-radius case.

This proves (3.3) because $|h(B)-h(A)|\le |A-B|$ and $k<c$. In particular no assumption of a continuous tour in the label parameter, or even of closedness of the set of hit times, was made.

## PROVED · Explicit bounds

**QUOTED inputs.** [Record G1 and its proof, steps 3–4](../record/tex/sec_G.tex#L50) give the convex hull perimeter $P(0)=2\pi d$, $P(t)\le L(t)$ and, a.e. before the first hit,
$$
 P'\ge v P/R\ge2v .
$$
In the first inequality one can use $R$ in place of the diameter since all maximizing ranges are at most $R$. In the second, $H(t)$ lies in the hull by winding, so $R$ is at most the diameter, at most $P/2$. [Record E5, proof](../record/tex/main.tex#L609) gives $L^2(t)\ge4\pi^2d^2+8\pi^2v(dt-(1-v)t^2/2)$ for $t<d/(1-v)$.

Use (3.3) and take the left limit at $d/(1-v)\le t_*$. This gives
$$
 \frac Td\ge D_3(v)=\frac{1+c(v)\max\{2\pi+2v/(1-v),\ 2\pi/\sqrt{1-v}\}}{1-v}.
$$
It improves both record bounds for all $0<v<1$. Its leading coefficient near one is $2c(1)$, numerically $6.4412354$.

For another improvement let $a_*=(1-v)t_*\ge d$. The first-hit label ensures $r(t)\le (1-v)(t_*-t)\le a_*$. By (3.3), $R(t)\le M=Z/(2b)+a_*$. Therefore $v\le P'\min(1/2,M/P)$ a.e. Integrate, using $P\le Z/c$, to obtain
$$
 vt_*\le\int_{0}^{Z/c}\min(1/2,M/x)\,dx
 \le \frac{Z}{2b}(1+\log(b/c))+a_*\log(b/c).
$$
For the last inequality first use $M_0=Z/(2b)$. Increasing $M_0$ by $a_*$ affects the integrand only above $2M_0$, by at most $a_*/x$. The dropped initial integral is nonnegative. Rearranging and using $a_*\ge d$ yields
$$
 \frac Td\ge D_R(v)=\frac{1}{1-v}
 \left[1+\frac{2b}{1+\log(b/c)}
 \max\left(0,\frac v{1-v}-\log(b/c)\right)\right].
$$
Since $b>c$, $b/c>1+\log(b/c)$, giving the strict asymptotic improvement in the table. The evaluation $m(1)\simeq0.426447$, $c(1)\simeq3.220618$ is NUMERICAL. The displayed formulas with a unique root define the exact constants. Both inequalities scale linearly in $d$.

## Referee checks and live questions

**REFUTED as a proof shortcut.** The scalar distance to Harry on a gap can dip below both endpoint values, even on a straight chord between equal radii. A variation estimate from a sum on actual times cannot use these artificial dips. Linear interpolation of the scalar data fixes the problem. A simple estimate of the length of an unordered set by Hausdorff measure alone also fails to pay the boundary term in the first minorant. The parity argument pays it. Neither proof takes derivatives at a collision.

**HEURISTIC ranking for the next iterations.**

1. C1, $T/d\le\exp(C/(1-v))$ near one, 60%. Analytic control in a variable adapted to landing could avoid repeated factors of $p$. Singularities a distance $O(1/p)$ away in the sweep coordinate threaten direct estimates. This would save a logarithm in $\log T$.
2. A successful path with $T/d\le K/(1-v)^2$ must align all labels still at range $\ge \delta d/(1-v)$ during an intermediate window to within a vanishing angle, 85%. The energy identity supports it. Rapidly varying reference directions are the main test. This would constrain C5 but does not itself rule out a quadratic bound.
3. C3, a universal cubic lower bound, 35%. Long near-alignment should be unstable in forward time. An exact preparation with bounded radius on a ray would refute it and give quadratic order.
4. C4 for three fixed distinct labels, 65%. A steering maneuver at equal speeds before the final chase may line them up. A nonzero minimum transverse separation for every bounded preparation would obstruct this route. This would improve the finite-label exponent but makes no uniform circle prediction.
5. C2, $\log(T/d)=\Theta(1/(1-v))$, 20%. The sweep suggests exponential costs, but this might be an artifact of the preparation. A subexponential construction or a superexponential obstruction would refute it.

**Most important missing lemma.** Control the noncircular residual of the landing through the full nonlinear sweep with a cost $C^p$ for an absolute $C$. Round 4 returns to the upper bound. The next lower-bound target is the alignment assertion above and its implications for the polynomial question.
