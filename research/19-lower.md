# Round 19 · Charging the earlier target's closing loss during a reversal

**PROVED.** Write $P=1/(1-v),\ p=\lceil P\rceil$. Then
$$
 \boxed{\quad \liminf_{v\uparrow1}\frac{T(v)}{dP^2}
 \ \ge\ 2\left(1+\min\left\{\frac{235580962333}{34359738368},
 \frac{961}{1000}(1+e^{\pi/\sqrt3})\right\}\right)>15.71 .\quad} \tag{19.1}
$$
The coefficient is explicit. A threshold for a given loss in the limit is not computed. The argument uses an exact certificate for a scalar piecewise affine function. The certificate needs no integration of trajectories.

| Range | Lower bound for $T/d$ | Upper bound for $T/d$ | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with some QUOTED inputs in [round 7](07-lower.md) |
| $99999/100000\le v<1$ | also the observation inequality (19.6) | same | PROVED |
| $v\uparrow1$ | (19.1) in the liminf | $(V/v)(Cp^{2/3}\log^4 p)^p$ | PROVED here and in [round 18](18-upper.md) |
| $v=1/2$ | $33.1958\ldots$ | $140000$ | PROVED in rounds 7 and 16, lower decimal NUMERICAL |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED in [round 6](06-upper.md) |

## HEURISTIC selection and tests

1. On every early pair of arms the transverse thickness is $P^{1/2+o(1)}$ in physical units when $d=1$, 40%. The first straight run suggests that power. A curve tangent to a set of trajectories staying near Harry could create a much thinner exterior indentation. A two-sided estimate could help exclude quadratic growth.
2. The action $\int dt/r(t,q)$ in a long nearly aligned block is strictly convex in the final radial coordinate $q$, 40%. This holds for coasting along a ray. Strong reversals earlier in the block might destroy convexity. A proof would help rule out synchronized separation of the two arms.
3. The steering needed to make a directed decrease more efficient costs additional closing time for the earlier label, 90%. The bearing difference and the earlier bearing cannot both use the full velocity in most configurations. Antipodal bearings are the test case. This should raise the universal coefficient.
4. One fixed charge against the accumulated lost closing time works at every drop size, 75%. An arbitrarily fine subdivision of chronological decreases might defeat repeated charging. A proof using one large decrease and charging all smaller ones separately could give a coefficient above 15.5.

The straight radial chase of a nearer point in the required order uses zero excess closing time and must stay admissible. The opposite order, even for only two points, gives a legitimate test of the improved inequality. Only the circle has the late twice-covered interval of [round 15](15-lower.md). The derivative test below minimizes over the full unit velocity ball, including circular motion and waiting. The certificate is restricted to high speeds. At zero speed this attempt to charge the cost of an angular change in the relative order would lose its source of gain.

## PROVED · The two-target inequality

Use $v_0=99999/100000$, $c=39/1000$. Let $g$ be a positive continuous piecewise affine function on $[-1,1]$, $g(1)=1$. On each piece write $g(q)=a-k q$ with $a>0,\ k\ge0$. Suppose for that piece with $m=\max|q|$ and $A=v_0 a$ we have
$$
 c A y^3+(A^2(1-m^2)-k(k+c))y^2-c A m^2 y+k(k+c)m^2\ \ge 0
 \qquad(y\ge1). \tag{19.2}
$$
The letter $a$ is local to this calculation. For $v_0\le v<1$ and two targets with hit times $\tau_i<\tau_j$, at any common observation time $t<\tau_i$ put
$$
 D=|S_j-S_i|,\qquad q=(r_j-r_i)/D,\qquad r_k=|S_k-H|.
$$
Then
$$
 \boxed{\quad (1-v)(\tau_j-t)\ \ge\
 (1-c)(1-v)(\tau_i-t)+c r_i(t)+D(t)g(q(t)).\quad} \tag{19.3}
$$
In particular, if $r_i(t)>r_j(t)$, the last term is at least $g(-1)(r_i(t)-r_j(t))$. Indeed on $[-1,0)$, $(g(x)/(-x))'=a/x^2>0$ on each piece. This is a trade between the chord term and a fraction of the earlier label's excess closing time. The same excess is never counted independently at every infinitesimal decrease.

**Proof.** Write $u=H'$, $e_i,e_j$ for the bearings, $l=|e_j-e_i|$, $y=(r_i+r_j)/D\ge1$. Away from both hits, the elementary geometry of [round 3](03-lower.md) gives
$$
 D'=v y l^2/2,\qquad
 (y^2-q^2)l^2=4(1-q^2),\qquad
 r_i'=v-u\cdot e_i,\quad r_j'=v-u\cdot e_j .
$$
The distance is bounded below by the positive initial separation. Consider the absolutely continuous quantity
$$
 \Phi=Dg(q)+c r_i+c(1-v)t .
$$
While in one piece its derivative a.e. is
$$
 a v y l^2/2+c-u\cdot(c e_i-k(e_j-e_i)).
$$
This formula holds a.e. also when $q$ spends time at a knot. An absolutely continuous real function has zero derivative a.e. on each level set (use differentiability and accumulation points), so either adjacent slope works there. The norm squared of the vector in the last term is $c^2+k(k+c)l^2$ since $e_i\cdot(e_j-e_i)=-l^2/2$. For $l=0$ the derivative is nonnegative. Otherwise it suffices, by squaring positive sides, that
$$
 cAy+A^2y^2l^2/4\ge k(k+c).
$$
For fixed $y\ge1$, the expression $(1-q^2)/(y^2-q^2)$ is nonincreasing in $q^2$. The denominator is positive before contact. With $y>1$ we can replace $q^2$ by $m^2$, clear the denominator and obtain (19.2). At $y=1$ one has $l=2$ and $|q|<1$. For $m<1$ the same proof works. If $m=1$, first use $y>1$ in (19.2) with $m=1$, so $cAy\ge k(k+c)$ and the limit at 1 suffices. This also treats exactly antipodal bearings.

Hence $\Phi$ is nondecreasing up to the earlier hit by integration and continuity. There $q=1$, $D=r_j\le(1-v)(\tau_j-\tau_i)$ and $r_i=0$. Rearrangement proves (19.3). There is no derivative evaluated at a collision.

## PROVED · Exact certificate

Use $N=8192$, $K_0=2^{24}$. Starting at $j=N$ with $f=K_0N$, work down through $j=-N+1$. On the interval $[(j-1)/N,j/N]$ use right-end height $f/(K_0N)$, slope $-k_0/K_0$ with a nonnegative integer $k_0$. The affine intercept is $(f+j k_0)/(K_0N)$. Pass to $f+k_0$ at the next step. The following finite rule specifies and checks the slopes in [dual19.py](certificates/dual19.py).

* Choose the integer by binary search between 0 and $16K_0$, testing the cubic condition and positive intercept. At each midpoint replace the lower endpoint if valid, the upper otherwise. Stop at width 1 and verify the lower endpoint again. No optimality or monotonicity of the search test is assumed.
* The cubic after clearing the common positive denominator has coefficients $a_3,a_2,a_1,a_0$ with $a_3>0,\ a_1<0,\ a_0\ge0$. Its derivative has one negative and one positive zero, and the negative critical value is strictly positive since the polynomial decreases from it to the value at 0. If the derivative at 1 is nonnegative the minimum on $[1,\infty)$ is the value at 1. Otherwise the minimum is nonnegative exactly when the cubic discriminant is nonpositive. For example, translate to a depressed cubic $a_3(z^3-3b^2z+w)$ with $b>0$. The two critical values are $a_3(w\pm2b^3)$ and the discriminant is $-27a_3^4(w^2-4b^6)$, proving the sign test.
* The script multiplies by $S^2 N^2$ with $S=K_0N\,100000$, using $m=\max(|j|,|j-1|)/N$. This gives exactly the four integers tested there. All 16384 intervals passed. The result is
$$
 g(-1)=235580962333/34359738368>6.856 . \tag{19.4}
$$
For the other coefficient, the script bounds $\pi$ below by alternating sums for $16\arctan(1/5)-4\arctan(1/239)$, $\sqrt3$ above by $1.732051$, and the exponential below by the sum through degree 14. These rational comparisons give $e^{\pi/\sqrt3}>6.1336$. No floating-point comparisons are in the certificate.

## PROVED · One chronological charge

At observation time $t$ let $L$ be the measure of a measurable set of ranges each occurring at least twice among distinct surviving labels. Write $F_v=e^{\pi v/\sqrt{4-v^2}}$. Use the maximum $M$, its time $\tau$ and the drop $\Delta$ to a subsequent minimum as in [round 17](17-lower.md), taking the closure of the observed first-hit times. Put $a=(1-v)(\tau-t)$. Recall that
$$
 M\ge L,\qquad a\ge M+(1+F_v)(L-\Delta)_+ . \tag{19.5}
$$
Indeed both preimages of every double level below $M-\Delta$ must precede the maximum. After interpolating from the value zero at $t$, the net upward change to the maximum is $M$ and the downward variation is at least $(L-\Delta)_+$ by the crossing argument of round 15. Each unit up costs at least one and each unit down at least $F_v$ in this clock. Those estimates concern only the time **up to** the maximum.

If $\Delta>0$ apply (19.3) to the maximum and subsequent minimum by approximation in the closed time set, using only the radial lower bound on its last term. For $\Delta=0$ use closing $a\ge M$. Thus
$$
\begin{split}
 (1-v)(T_{\rm path}-t)
 &\ge (1-c)a+cM+g(-1)\Delta\\
 &\ge M+(1-c)(1+F_v)(L-\Delta)_++g(-1)\Delta\\
 &\ge \big(1+\min\{(1-c)(1+F_v),g(-1)\}\big)L . \tag{19.6}
\end{split}
$$
This bound applies to any path with the stated observation, including after some other labels have been caught. It can also be used before the first hit on the entire range interval between the minimum and maximum on the circle, excluding endpoints.

For the limit take $d=1$ by similarity. If the liminf is finite choose any sequence approaching it by successful paths with a fixed budget $KP^2$. For $0<\alpha<\beta<1$ and arbitrary small $\epsilon>0$, [round 15](15-lower.md) gives after subsequence selection a fixed scaled time $M_0$ at which $L/P\ge2(\beta-\alpha)-3\epsilon$ for all sufficiently large indices. The observation at $M_0P$ is made before the hits of those labels. Apply (19.6), divide by $P$ and take the limit. Then let the endpoint and measure losses go to zero. This yields (19.1). The infinite-liminf case is immediate.

## Hostile checks and ranking

* **Abandoned as a proof**, replacing the upper estimate on the separation in [round 9](09c-line.md) by a lower estimate of matching order. A narrow exterior indentation can separate two material arcs. Protection of a disk around Harry does not establish that every such indentation encloses the disk. The lower-thickness question is still open.
* **Abandoned as a proof**, assuming convexity of a time integral of reciprocal range in later range coordinates. The individual maps can change orientation through earlier turns. No sign of the second derivative was established.
* The finite certificate controls the steering by a norm over the entire unit ball, including zero. A binary search with a missed feasible slope could weaken the bound but cannot validate an invalid slope. The limiting comparison is independent of how the hit-time infimum is approached.

**HEURISTIC ranking after proof.**

1. A coefficient below $2/3$ in the logarithmic upper bound, 70%. Angular distortion on two scales could multiply the available analytic width. An unavoidable periodic modulation with rate of decay tied to the oscillation frequency would obstruct this route.
2. $T/(dP^2)\to\infty$, 70%. Separating the two limiting occurrences should cost more than the scalar reversal estimates. A uniformly quadratic construction would refute it.
3. C1, $\log(T/d)\le CP$, 55%. A nearly autonomous preparation with a larger angular drift could achieve it. A superexponential lower bound would refute it.
4. C3, $T/d\ge cP^3$, 40%. A bounded-order family of pair costs is still too weak. A subcubic construction would refute it.
5. C2, $\log(T/d)=\Theta(P)$, 25%. Both a polynomial construction and a superexponential lower bound remain possible.

**Most important missing lemma.** Can one produce a log-bearing variable of analytic width comparable to $p$ for total preparatory time $\exp(O(p))$? Next test powers of the log-bearing distortion and whether a continuous steering law can act with a much faster contraction at one end than its expansion at the other.
