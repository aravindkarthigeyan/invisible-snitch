# Round 9 · Fast departures and an obstruction to putting the front on a line

Write $P=1/(1-v)$, without rounding. In this round all thresholds phrased as “sufficiently large” are **not computed**. The coefficient $10^{-12}$ below is absolute.

**PROVED.** Fix any $K\ge1$. For sufficiently large $P$ depending on $K$, no path successful by $K dP^2$ can have all its surviving labels on any single straight line at any time
$$
 0\le t\le 10^{-12} dP\log P . \tag{9.1}
$$
In particular **C5 is REFUTED**. Reaching a single ray from Harry at ranges at most $K dP$ by such a time would allow a single straight chase completing by $(K+1)dP^2$. An empty surviving set is covered by (9.1) as well. Neither a quadratic deadline without collinearity nor C1–C3 is decided here.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All paths on the circle, $0<v<1$ | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED, with QUOTED inputs [round 7](07-lower.md) |
| $0<v\le1/2$ | same | also $U_8$ and the [smaller slow-speed bounds](00-baseline.md) in their ranges | PROVED and QUOTED |
| $v\uparrow1$ | $\liminf T/(dP^2)\ge1/J(1)$ | $\log(T/d)\le2p\log p+O(p)$ | PROVED |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| Paths attaining collinearity in (9.1), $v\uparrow1$ | $T_{\rm path}/(dP^2)\to\infty$ | none used | PROVED here |
| Early constant-velocity class of [round 7](07b-prefix.md) | also $10^{-5}DP\log P$ | $U_2$ for the specified prefix parameters there | PROVED |

## HEURISTIC selection before proof

1. A positive measure of labels, indexed by times of crossing a fixed range, cannot stay at sublinear range through a later fixed fraction of $P$ (75%). A long stay requires alignment with a distant label, which should send freshly departing labels far away. Repeated small turns giving long delays to many labels would refute this. It would give a macroscopic family of trajectories.
2. In any quadratic-time sequence the limiting velocity before the first hit must have norm one almost everywhere (55%). The local departure speed is almost two. Oscillations could hide some of the resulting length in the limit. This would establish strong convergence of the velocities and control all intermediate timescales.
3. Exact collinearity with a quadratic budget is impossible by time $cP\log P$ for some $c>0$ (55%). Two fast departures at the same time may become indistinguishable at scale $P$, yet demand separate intervals on the line. A limiting front with only one occurrence of each fast departure would defeat this.
4. The same proof rules out **approximate** collinearity at arbitrarily late times (20%). A thin, bent curve can retrace an interval in the limit. Exponentially small gaps have to be distinguished from zero. A proof would exclude the whole quadratic regime.

**Initial tests.** The result needs the full circle. In particular it would be false for two or three labels by [round 4](04-upper.md). A wait of macroscopic duration contradicts the energy bound on the first-hit label. Circular motion is allowed in every estimate and could in principle have given a weak limiting speed less than one. Straight starts pass the obstruction of [round 5](05-lower.md) only with a larger deadline. No change to the small-$v$ results is claimed. We pursue the first three conjectures.

## PROVED · Setup under a putative quadratic budget

Use $d=1$ and any sequence with $P\to\infty$ and deadlines at most $K P^2$, fixed $K\ge1$. We will pass to subsequences. Write $u=H'$, $X=S-H$, $\rho=|X|$, $e=X/\rho$ in **physical units**. Put $a=1/8$, $b=1/4$. No label is caught before time $P$. By G1 and length accounting as in [round 3](03-lower.md), the first hit is by $KP/(2v)$. Use its label as a reference, with subscript $*$. Through $bP+P^{1/5}$ we have, for large $P$,
$$
 \rho\ge1-t/P> .7,\qquad
 \rho_*\le K,\qquad \int |u-e_*|^2\,dt\le 2K .
$$
Indeed the reference bound follows by closing and $v\to1$, and the integral by the accounting identity at its hit. In particular $|e_*'|\le |u-e_*|/.7$. At time $aP$ choose a label $N$ at range at least $.01P$. G1 gives convex hull perimeter $\ge2vaP$, and all supports relative to Harry are bounded by the largest range, so this is possible. It stays at range $\ge.009P$ to $bP$ by closing.

For each of the two initial-circle arcs from $N$ to the reference, use the parameter $\xi\in[0,1]$ proportional to physical arc length of its image at $bP$, starting at $N$. The total length there is at most $KP$ by (3.3). Consequently
$$
 X_P(t,\xi)=X(Pt,\xi)/P
$$
is $K$-Lipschitz in $\xi$ by noncontraction and 2-Lipschitz in $t$ on $0\le t\le b$. Keep the two arcs separate. All arguments using either arc use the same time and reference.

### Choosing the range at which to index departures

Fix $R_0=10(K+1)$ and take $h=P^\gamma$, $0<\gamma<1/5$. For each $s\in[a,b]$ set $w_s=e_*(Ps)$. For all but a set of $s$ of measure tending to zero,
$$
 \int_{Ps}^{Ps+h}|u-w_s|\,dt=o(1)
$$
uniformly on the good set. In fact the average integral over $s$ is $O_K((h+h^2)/\sqrt P)$ by Fubini, the derivative bound for $e_*$ and Cauchy–Schwarz. Here and in this proof constants in $O_K$ are not computed. The next observation prevents a whole interval of small ranges from lying on the forward axis.

**Small-range observation.** Uniformly in $s\in[a,b]$ and any unit vector $w$, the measure of radii $r\in[R_0-1,R_0+2]$ such that $rw$ is within $\epsilon$ of the actual front at $Ps$ tends to zero as $\epsilon\to0$ along the sequence.

*Proof.* Suppose otherwise. After a subsequence the nonempty compact sets of such radii converge in Hausdorff distance to a compact set $E$ of positive measure. Indeed each small open neighborhood of the limit contains the sets eventually. For each such approximate point integrate backward from $rw$. The error does not increase by noncontraction, so its range stays above $.7$ for sufficiently small $\epsilon$. The following argument uses real starting radii as the variable in a complex extension. Whenever the solution has range at least $1/2$ to time 0, the backward map at time 0 is holomorphic on the complex disc of radius $.01$ about that starting radius, and all increments there have norm at most the initial increment. This is the complex contraction calculation in [round 5](05-lower.md), with no quiet interval needed. The maps on overlapping discs agree. At centers approximating $E$ the initial position has norm $1+o(1)$.

Take an accumulation point $r_*$ of $E$. By local uniform boundedness and compactness of bounded holomorphic functions on smaller discs, extract a limiting holomorphic map near $r_*$ with real values on the real diameter. Its bilinear square equals 1 on the nearby points of $E$ by the increment bound and Hausdorff convergence, hence identically by the identity theorem. Now step toward the smaller radius $1/4$ by increments at most $.002$. At each new real center the time-0 norm tends to 1 by the previous limit. The real solution already exists by the preceding disc construction, and **throughout its history** its range is then at least $1-o(1)-s>.7$ by the speed bound. We may extend on a fresh $.01$ disc and pass to a further subsequence. The same identity holds by overlap. Only finitely many steps are needed. A terminal radius $1/4$ is impossible for a trajectory starting at radius $1+o(1)$ since $s\le1/4$. This proves the observation. We used only local uniform compactness, which also follows by Cauchy estimates and Arzelà–Ascoli on successively smaller closed discs.

Use a threshold $R\in[R_0,R_0+1]$ for the quantity $\rho(Ps)+s$, nondecreasing in $s$ for each label. There exists a choice $R=R_P$ and sets of good $s$ of asymptotically full measure in $[a,b]$ for which **every** label at this threshold satisfies
$$
 X(Ps+h)/h=-2w_s+o(1) . \tag{9.2}
$$
To see this, for a fixed angular exclusion $|e(Ps)-w_s|\ge\eta>0$ and on the quiet windows, the assertion follows uniformly. Put $x=X\cdot w_s$ and $B=x+\rho$. Its derivative is
$$
 B'=(v w_s-u)\cdot(e+w_s).
$$
Thus it changes by $o(1)$ on the window. Initially $B/\rho\le2-\eta^2/2$. Since $\rho$ can drop by only $h/P=o(1)$,
$$
 \rho'=v+1-B/\rho+(w_s-u)\cdot e
$$
first gives at least linear growth up to an integrated $o(1)$ error, with slope $\eta^2/3$, then $\rho(Ps+h)=2h+o(h)$ by integrating $B/\rho=O_{K,\eta}(1/(1+t-Ps))$. This implies (9.2). For each $s$ the excluded radii are within $(R_0+2)\eta$ of the front in the sense of the observation. Integrate over $s$ and then select $R$ by averaging. Let $\eta$ tend to zero sufficiently slowly by a diagonal choice, retaining the uniform conclusion. The sets here are measurable by continuity and compactness of the original circle, using non-strict distance thresholds for exclusions.

On each of our two arcs let $\xi_P(s)$ be the **first** parameter from $N$ where $\rho(Ps)+s\le R$. Such a point exists and equality holds there by continuity. It is an interior point and $\xi_P$ is nondecreasing. Call this the label indexed by $s$. If $s_2\ge s_1+h/P$ and $s_1$ is good, these labels at any time after $Ps_1+h$ through $bP$ have distance at least $(2-o(1))h$. Indeed the later label has range at most $R$ at $Ps_1+h$, whereas (9.2) applies to the earlier one. Use noncontraction. This conclusion is valid even across the two arcs.

## PROVED · How many of the indexed labels can stay close?

For either branch and fixed $t\in(a,b]$, the following bound holds in scaled time, for any fixed $\delta>0$:
$$
 \big|\{s\in[a,t]:\rho(Pt,\xi_P(s))\le\delta P\}\big|
 \le 10^6\delta+o(1). \tag{9.3}
$$
We give constants because this estimate later makes the time coefficient absolute. Discard the exceptional $s$ in (9.2) and use physical departure times $z=Ps$ for the rest of the proof. Call the remaining set in question $A$. If empty we are done. Up to $Pt$ let $M(y)$ be the supremum of $\rho(y)+y/P$ over labels indexed by $z\in A$ with $z\le y$, zero for the empty set. This is nondecreasing, at most $\delta P+1$. Times $z\in A$ before $M$ reaches $h$ occupy at most $h$ in length, because $M(z+h)>h$ when $z+h\le Pt$.

Consider a nonempty interval on which $D\le M<2D$ for $D=2^j h$, $j\ge0$. Omit $3D$ from its right end. Work from just inside the left end, losing arbitrarily little length there. Choose a reference among the labels already included with range at least $D/2$ at this start. It has range in $[D/3,2D]$ through the interval by closing and the definition of $M$. Its direction $e_0(y)$ satisfies
$$
 \int |u-e_0|^2\le 2(2D+1)\le6D,\qquad |e_0'|\le3|u-e_0|/D .
$$
Remove all times $z$ for which some forward interval of length at most $3D$ starting there has average of $|u-e_0|^2$ exceeding $10^{-4}$. This removes length at most $18\cdot10^4 D$ by the interval covering bound. For clarity, extend the integrand by zero, enlarge the witnessing intervals slightly to open intervals retaining strict inequality, cover compact subsets by finitely many, then greedily take disjoint intervals longest first. Their triples cover the compact set, and their lengths sum to at most $6D/10^{-4}$. Inner regularity gives the stated estimate.

At a remaining $z\in A$, put $w=e_0(z)$. Throughout $[z,z+3D]$ we have $|e_0-w|\le.09$ by integrating the derivative bound. On every initial subinterval of length $\ell\le3D$ the mean of $1-u\cdot w$ is at most $.1$ by Cauchy–Schwarz. In particular $w$ differs from $w_s$ by at most $.1+o(1)$ using the quiet window of length $h$. Thus for the departing label $Y=-w\cdot X$ is at least $1.8h$ at $z+h$ by (9.2). Thereafter $Y'=vY/\rho+u\cdot w$. While $Y\ge0$ we obtain
$$
 Y(z+\ell)\ge1.8h+.9\ell-h\qquad(h\le\ell\le3D).
$$
This prevents loss of positivity and gives $Y(z+3D)>2D$, a contradiction. Endpoints of the level intervals do not affect lengths. Summing the removed lengths costs at most $h+(180003)\cdot2(\delta P+1)$. Divide by $P$ and add back the exceptional times to obtain (9.3).

Continue with [the limit, tangents and collinearity proof](09b-limit.md).
