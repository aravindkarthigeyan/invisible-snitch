# Round 25 · Counting reversals on the limiting time set

**PROVED by analysis and exact finite certificates.** For $P=1/(1-v)$,
$$
 \boxed{\qquad\liminf_{v\uparrow1}\frac{T(v)}{dP^2}
 \ \ge\ \frac{1662104594}{102129375}>16.274.\qquad} \tag{25.1}
$$
The improvement over [round 23](23-lower.md) uses a new separation result. A continuous limiting time graph could in principle have lost the two occurrences through oscillations of vanishing amplitude. [Part A](25a-determinant.md) prevents this at almost every level. That allows an estimate for **every fixed finite list in the limit** with no required control of the error in a three-target inequality at vanishing drop sizes. No finite-speed threshold for (25.1) with a given loss is computed.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$ | PROVED with QUOTED input G1 in [round 21](21-lower.md) |
| $v\uparrow1$ | (25.1) | $(V/v)(C\log p)^p$ | PROVED here and [round 22](22-upper.md), $C$ uncomputed |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

## HEURISTIC selection and tests

1. Two arms departing at almost every time have polynomial separation in the $P$ scale, 40%. For a straight first run the power is visible. A ray tangent to the pulled-back circle might give exponentially closer arms. A general polynomial lower floor might exclude quadratic deadlines.
2. If a common observed range is repeated on material arms separated by at least $e^{-BP}$, coalescing scaled hit times are possible only on a null set of limiting levels, 75%. An arbitrarily long thin fold tests this. The area contraction of a two-dimensional disk on the way back from near contact can be made even stronger than the separation exponent. Success would preserve multiplicity through the limit.
3. A fixed extra charge of at least $.5$ per unit of the union of all chronological decreases survives by repeated use of a third witness, 75%. Overlapping decreases prevent simply adding separate three-target inequalities. A finite list with nested excursions is the main test. This could give a coefficient above $16.2$.
4. The limit graph cannot make any substantial decrease at bounded total time cost, 30%. A simultaneous reversal by a single pulse could defeat this. Combined with the second statement this would give superquadratic growth.

Two or three labels alone supply no positive-measure set of double levels. The area argument uses a high-speed sequence and a bounded quadratic budget. It would give no corresponding improvement of the small-speed coefficient. Every velocity in the closed unit disk, including a wait or circular motion, is allowed. Similarity reduces the proofs to $d=1$. We prove the second and third statements.

## PROVED · The limiting time graph

If the liminf is finite, fix any sequence approaching it with successful paths, approximating the infimum, and a fixed deadline budget $KP^2$. Retain fixed losses $0<\alpha<\beta<1$, $\eta>0$ with $2(\beta-\alpha)-3\eta>0$. In [round 15](15-lower.md) take the compact set of levels $A$ there, of length
$$
 L\ge 2(\beta-\alpha)-3\eta.
$$
The finitely many bracketing **pairs** of material subarcs are contained in the interiors of the two opposite branches from $N$ to the first-hit label in [round 9](09-lower.md). Keep these subarcs divided into the two families by branch. The observations of [round 23](23-lower.md), now with the losses held fixed and only the bearing tolerance tending to zero, give a sequence of times $t_0$ at which both families survive, with a fixed lower range $c>0$ in units of $P$, all unit bearings differing by $o(1)$, and **each** $y\in A$ attained at exactly that scaled range on both families. In detail the strict bracketing intervals persist for all sufficiently late fixed limiting times. For successively smaller bearing tolerances use a finite search interval after such a time as in round 23, taking indices sufficiently late for the brackets, the positive floor and the energy averaging estimate. This gives the same fixed $A$ on the whole subsequence.

There is a finite constant $B$ with the cross-family distance bound $e^{-BP}$ required in [part A](25a-determinant.md). At $\beta P$ each of the two whole branches has arclength at least $c_0P$ for a fixed $c_0>0$, since $N$ is far and the reference close. The selected parameter intervals stay a fixed positive fraction away from both endpoints in the normalized arclength coordinates there. Thus both paths in the material circle between any cross-family pair have length at least $c_1 P$ at $\beta P$, for a fixed $c_1>0$. By closing all ranges up to that time are at least $1-t/P$. The spatial variational equation bounds length amplification from time 0 by
$$
 \exp\!\left(\int_0^{\beta P}\frac{v\,dt}{1-t/P}\right)
 =(1-\beta)^{-vP}.
$$
On the initial circle the chord is at least $2/\pi$ times the shorter arc. By noncontraction to $t_0$, the scaled distance is therefore at least $(2c_1/\pi)(1-\beta)^{vP}$. We may take $B=1+\log(1/(1-\beta))$ for sufficiently large indices. Constants $c,c_0,c_1$ need not be computed.

Apply part A. Take the closure of the pairs $(\lambda,r)$ of scaled hit time $\lambda=(\tau-t_0)/P^2$ and scaled range $r$ at observation for the selected survivors. Adjoin $(0,0)$. These are nonempty compact subsets of $[0,K]^2$. Pass to a further subsequence converging in Hausdorff distance. Each pair of limiting points satisfies $|r_2-r_1|\le|\lambda_2-\lambda_1|$ by separation and closing. The limit is the graph of a function $x$ on a compact set $S\subset[0,K]$ containing $0$, with $x(0)=0$, $0\le x(s)\le s$. Each positive-time point can be approximated by actual selected labels. The maximum of $S$ is no larger than the limiting normalized deadline.

Almost every $y\in A$ occurs at **two distinct times** in $S$. For a fixed retained $y$ choose the cross-family pair at that exact range at every index. Pass to a subsequence on which both times converge. The limits are distinct by part A. The compact limiting graph is unchanged, so this works separately for every retained $y$ without a simultaneous subsequence for all choices.

## PROVED · Inequalities on the limiting graph

Set
$$
 F_*=6.1336,\quad h=6.6336,\quad A_0=1+h=7.6336,\quad
 c_d=.085,\quad g_d=7.292 .
$$
For $i<j$ in $S$, $j-i\ge x(j)-x(i)$. For a decrease $\Delta=x(i)-x(j)>0$,
$$
 j-i\ge F_*\Delta,\qquad
 j-i\ge g_d\Delta-c_d(i-x(i)). \tag{25.3}
$$
Indeed use [round 15](15-lower.md) and (19.3) of [round 19](19-lower.md) on approximating pairs, then pass to the limit. [price25.py](certificates/price25.py) checks the hypothesis of (19.3) with $c_d$ on every one of the $16384$ pieces using the cubic verifier of round 19. It gives the actual last price $250555977469/34359738368>g_d$. The estimate $F_1>F_*$ was certified in round 19.

For every $k<i\le j$ in $S$ with $x(k)\le x(j)\le x(i)$,
$$
 j-k\ \ge\ x(i)-x(k)+h(x(i)-x(j)). \tag{25.4}
$$
For $\Delta=0$ use the rising slope. For $k=0$ use (25.3) and $i\ge x(i)$. Otherwise suppose this fails and put
$$
 e=\frac{i-k-(x(i)-x(k))}{\Delta},\qquad W=\frac{j-i}{\Delta}.
$$
Then $e\ge0$, $W\ge F_*$, $e+W<h$, so $e<.5$, $W<7$. Choose actual triples approaching these three graph points. Rescale space and time by the physical observed range difference of the last two, $(\Delta+o(1))P$. The observed bearings agree to $o(1)$, so $q(0)\to-1$ in [round 23A](23a-turn.md) and its $A(0)\to(x(i)-x(k))/\Delta\ge1$. Its $E$ tends to $e$ and its $W$ to the present $W$. The earlier scaled hit time multiplied by $1-v$ stays bounded since $\Delta$ is fixed positive. Thus (23.2) implies $e+5\log(W/F_1)\ge .74$. Yet
$$
 e+5\log(W/F_1)\le e+W-F_*<.5
$$
by $\log u\le u-1$, $F_1>F_*>5$. This proves (25.4).

## PROVED · Repeating the price without counting a turn twice

For a finite subset $J\subset S$ containing zero, let $D(J)$ denote the union of the open intervals $(x(j),x(i))$ for $i<j$ in $J$. These intervals need not be disjoint. Let $z=\max J$. We claim
$$
 z\ge x(z)+A_0|D(J)|. \tag{25.5}
$$
Use induction on cardinality. If the maximum $M$ of $x$ on $J$ is zero the result is immediate. Otherwise take $i$ attaining $M$ and $j$ attaining the minimum $m$ on the points from $i$ onwards, allowing $j=i$. Let $k$ be the last point strictly before $i$ of value $\le m$. It exists because $x(0)=0$. Put $J'=J\cap[0,k]$. Every decreasing crossing of a level below $m$ ends at a point of value strictly below $m$, which must be before $i$ and thus at or before $k$. Consequently
$$
 |D(J)|\le |D(J')|+M-m.
$$
Apply the inductive hypothesis at $k$, (25.4) from $k$ to $j$, and the rising slope from $j$ to $z$. Adding gives
$$
 z\ge x(k)+A_0|D(J')|+M-x(k)+h(M-m)+x(z)-m,
$$
as required. This handles an arbitrary number of overlapping or nested excursions.

For the same finite list we have two terminal bounds, writing $\Delta=M-m$, $L_J=|D(J)|$. The first uses (25.5) at $k$ followed by (25.4). The second uses (25.5) up to $i$ and then (25.3). Both prefixes contain all the decreases crossing levels below $m$. Thus
$$
 z\ \ge\ M+A_0(L_J-\Delta)+h\Delta,\qquad
 z\ \ge\ M+(1-c_d)A_0(L_J-\Delta)+g_d\Delta.
$$
These are also true for $M=0$ or $\Delta=0$ by the preceding argument and $i\ge x(i)$. Take the second inequality with weight
$$
 \theta=\frac1{1+g_d-(1-c_d)A_0}=\frac{125000}{163407},
$$
and the first with weight $1-\theta$. The $\Delta$ terms cancel. Since $M\ge L_J$,
$$
 z\ge \big(1+A_0-c_d A_0\theta\big)L_J . \tag{25.6}
$$

Take increasing finite lists containing zero and exhausting a countable dense subset of $S$. Their sets of downward crossings exhaust $D(S)$ by continuity of $x$ and strictness of the witness inequalities. Almost every level with two distinct occurrences belongs to $D(S)$. Indeed, for each rational time separating two such occurrences discard the supremum and infimum of the values strictly on each side of that cut. This discards only countably many levels in total. For any other double level, a larger value to the left and a smaller one to the right give a downward crossing. This argument uses only values on $S$. In particular $|D(S)|\ge L$.

By (25.6) the limiting deadline is at least $(1+A_0-c_d A_0\theta)(2(\beta-\alpha)-3\eta)$. Let $\alpha,\eta\downarrow0$ and $\beta\uparrow1$ after this estimate. The resulting constant is (25.1). Similarity restores $d$.

## Failure checks and ranked HEURISTIC outlook

* **REFUTED as an abstract inference.** Multiplicity need not survive uniform convergence of Lipschitz scalar graphs. On each successive subinterval of length $1/n$ of a unit interval traverse the same height interval up, down, up with speeds of magnitude three. The graphs tend uniformly to the identity. All internal levels except mesh points have three preimages before the limit and one after it. Part A uses the planar motion to exclude this loss here.
* **Abandoned.** Direct summation over all prelimit reversals. The bound on the earlier time required by (23.2) would not be uniform on shrinking decreases. Passing to fixed finite lists **after** proving survival of multiplicity avoids this problem.
* **Unresolved.** The area estimate does not by itself prevent two initially near-coincident arcs from separating long before either is caught. A singular limit of an inverse map can fold onto a doubly covered curve.

1. Superquadratic growth, 75%. Paired arms must genuinely split before their hits on a set of levels of full measure in the selected set. Uniformly bounded quadratic paths would refute this.
2. C1, $\log(T/d)\le CP$ near one, 50%. A strategy not requiring a uniform analytic chart on the first straight front may achieve it. A stronger necessary logarithmic order would refute it.
3. A coefficient above $17$ from a higher price for a reversal with a preceding witness, 60%. The estimate only spends $.5$ of the turn gain. An efficient model of multiple reversals respecting all the witness costs below that coefficient would obstruct this method.
4. C3, a cubic lower bound, 40%. This would require a quantitative estimate beyond bounded $K$. A subcubic strategy would refute it.
5. C2, $\log(T/d)=\Theta(P)$, 25%. Polynomial growth or a superexponential lower bound refutes it.

**Most important missing lemma.** Show that the integrated reciprocal range needed to split two sheets cannot be matched over an entire interval of material labels. The next upper round tests whether a different first-contact path avoids the analytic width obstruction of round 24.
