# How many targets force a quadratic deadline?

**PROVED by analysis using [G1](../record/tex/sec_G.tex#L50).** Let $P=1/(1-v)$, $0<v<1$. Write $T_N$ for the supremum of the optimal deadlines over sets of at most $N$ directions. Write $U_N$ for the optimal deadline for the regular $N$-gon. The path can depend on the known set, but must be fixed before the actual label is chosen.

For every positive integer $N$,

$$
 \boxed{\displaystyle T_N(v)\ge U_N(v)\ge
 \frac{dP}{16}\min\{1+\log N,P\}.}
$$

Define the threshold for the worst configuration by

$$
 M(v)=\min\{N:T_N(v)\ge dP^2\}.
$$

Then even regular grids give the upper estimate

$$
 \boxed{\displaystyle M(v)\le\left\lceil 10^5\,64^{P-1}\right\rceil.}
$$

This improves the $10^{-4}dP\min\{\log N,\log P\}$ estimate in [Round 13C](13c-clusters.md), particularly when $N$ is exponential in $P$. The lower bound for fixed $N$ in [Round 4](04-upper.md) comes from a single point. The new estimate forces **any** constant in the uniform upper bound $T_N\le C(N)dP$ to satisfy $C(N)\ge(1+\log N)/16$ by taking $P\ge 1+\log N$.

## Which question does this answer?

Let $N_*(v)=\min\{N:T_N(v)\ge T(v)/2\}$. The [finite-to-circle limit](finite-to-circle.md) proves existence and divergence of $N_*$ as $v$ increases to 1. It also gives divergence of $M$ using the fixed-size upper bound. By [G2](../record/tex/sec_G.tex#L90), $T(v)/2>dP^2$, so $M(v)\le N_*(v)$. An upper bound for the smaller threshold gives **no upper bound** for the larger one. Nor does this argument improve G2 for the circle.

## Proof

Normalize $d=1$ by scaling time and distance together. Fix any successful path for the regular grid, with deadline $T$. Work up to a time $0\le t\le 3P/4$. Introduce auxiliary trajectories for **all** initial angles using the very same path. Each range at time $s\le t$ is at least $b(s)=1-s/P\ge1/4$ because its derivative is at least $v-1$. The auxiliary front never meets Harry during this argument. We require no auxiliary capture.

### 1. A uniform bound on bending

Denote the front at time $s$ by $\gamma_s(\alpha)$ in absolute coordinates. Put

$$
 A(s)=\exp\left(\int_0^s\frac{v}{b(u)}\,du\right)
      =(1-s/P)^{-(P-1)},\qquad A=A(t).
$$

The spatial derivative of $f(x)=v x/|x|$ has norm at most $v/|x|$. Its second derivative has norm at most $6v/|x|^2$ by differentiating the projection formula (three terms with coefficient one and one with coefficient three). The field $f(x-H(s))$ is continuous in time and smooth in space along this compact family, uniformly away from its singularity. Differentiating the integral equation in the angular parameter gives

$$
 |\partial_\alpha\gamma_s|\le A(s),\qquad
 |\partial_\alpha^2\gamma_t|
 \le A\left(1+\int_0^t\frac{6v}{b(s)^2} A(s)\,ds\right)
 \le A(1+24(A-1))\le24A^2.
$$

Both initial derivatives have norm one. The second inequality uses variation of constants with propagation norm at most $A(t)/A(s)$. The last step uses $b\ge1/4$ and $A'=vA/b$.

### 2. Short chords cover almost their own length in arc

For two targets whose positive ranges are $r_i,r_j$ with unit bearings $e_i,e_j$, the derivative of half their squared separation is $v(r_i+r_j)(1-e_i\cdot e_j)\ge0$. Thus every chord of $\gamma_t$ of length $D$ subtends a shorter initial angular interval of size $h\le\pi D/2\le2D$, using the initial chord $2\sin(h/2)$.

Set $K=24A^2$ and $\delta=1/(1000 A^2)$. For $D\le\delta$, the arc over that interval has length at most

$$
 D+Kh^2\le 1.1D.
$$

Indeed the velocity in the angular parameter changes by at most $K$ times the parameter increment. Both the arc length and the chord length differ from $h$ times the initial tangent speed on the interval by at most $Kh^2/2$. Also $4K\delta=0.096$.

### 3. Count missing intervals in capture order

List the grid targets by their actual hit times. These are distinct by noncontraction and continuity up to first contact. If two consecutive times are $a<c$, then their distance at $t$ is at most their distance at $a$, which is the later target's range at $a$. This is at most $(1-v)(c-a)$ by the range derivative bound up to $c$. Consequently the total $Z$ of the $N-1$ consecutive chord lengths at time $t$ satisfies

$$
 Z\le (1-v)(T-t).
$$

The chronological order can be arbitrary. Remove the $m$ chords longer than $\delta$, where $m\delta\le Z$. What remains is a path graph split into $m+1$ blocks, including isolated vertices. On the **parameter circle**, replace each retained chord by the shorter initial interval between its endpoints. The union of these closed intervals and all grid vertices has at most $m+1$ connected components because each block gives a connected set. Its complement has at most $m+1$ open arcs, each contained in one grid gap since every grid vertex was included. The conclusion also holds if the union is the whole circle.

Each missing arc has image length at most $g=2\pi A/N$. Suppose $N\ge10^5 A^3$. Then $g\le\delta/10$. Counting covered arcs with multiplicity only increases the upper bound on the full length $L$ at $t$. Hence

$$
 L\le1.1 Z+(m+1)g\le1.2 Z+0.1 .
$$

This step is why an argument based on a full auxiliary circle can charge a path that only catches finitely many points.

### 4. Apply winding before first contact

**QUOTED.** [Theorem G1](../record/tex/sec_G.tex#L50) gives $L\ge2\pi+2vt$ for this auxiliary front. Its proof uses winding number one about Harry and growth of the convex hull perimeter. The speed hypothesis is at most one throughout. Combining the inequalities gives

$$
 T\ge t+P(4+5vt/3)\ge P(4+t)
 \quad\text{if}\quad 0\le t\le3P/4,\quad N\ge10^5 A(t)^3. \tag{1}
$$

Indeed $(6-0.1)/1.2>4$ and $1/P+5v/3\ge1$. Taking $t=3P/4$ gives $A=4^{P-1}$ and the first expression in (1) equals $5P^2/4+7P/2$. This proves the estimate for $M$.

For $N\ge10^5$, take $t=\min\{3P/4,\log(N/10^5)/6\}$. Convexity on $[0,3/4]$ gives $-\log(1-x)\le(4\log4/3)x\le2x$, so $A(t)\le e^{2t}$. This makes (1) applicable. In the first branch $4+t\ge3P/4$. In the second branch $4+t\ge(1+\log N)/6$ since $\log(10^5)<15$. For $1\le N<10^5$ the single-target lower bound $T\ge P$ suffices. Taking infima and restoring $d$ proves the claimed joint estimate.

## Checks and limitations

**PROVED.** The lower bound allows waiting, variable speed and arbitrary turns. The auxiliary front is used only before possible contact. No estimate depends on a minimum separation at capture. The proof gives no path construction. The factor $64^{P-1}$ is sufficient and has no matching necessity proof.

**Lean subset.** [Sampling.lean](lean/Snitch/Sampling.lean) checks the short-arc and gap inequalities, the first deadline inequality and the quadratic comparison under their scalar hypotheses. The flow estimates, the circle covering argument, G1 and the choice of $t$ are paper arguments.

**CONDITIONAL.** A complementary upper bound $T_N\le C dP(1+\log N)$ uniform in $N,v$ would give $\log M(v)\ge P/C-1$. The fixed-size result supplies no such growth estimate. Even that complementary result alone would leave the large-$N$ upper bound for the full circle open.

## Why a matching order would still leave a question

**REFUTED as a logical implication.** The estimate $T_N\asymp dP\min\{1+\log N,P\}$, even with absolute comparison constants, would imply $T\asymp dP^2$ by taking the limit in $N$. It would not by itself imply $\log N_* = O(P)$.

To see the issue, consider the abstract monotone sequence

$$
 f_N(P)=dP\min\{1+\log N,P\}\left(1+2\,\mathbf 1_{\{\log N\ge P^2\}}\right).
$$

This sequence satisfies the proposed two-sided comparison with constants 1 and 3. Its limit in $N$ is $3dP^2$. For all $N<e^{P^2}$ it stays below half that limit. Its half-limit threshold is exactly $\lceil e^{P^2}\rceil$. This is a counterexample about inequalities, with no claim that these numbers are pursuit times. For the actual pursuit problem the missing upper estimate must control the fraction of the full deadline attained by a finite set.
