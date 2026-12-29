# Round 10 · Two additional straight approaches reduce the leading logarithmic cost

**PROVED.** For $p=\lceil1/(1-v)\rceil$ sufficiently large, $L=\log p$ and $V=1-1/p$,
$$
 \boxed{\qquad T(v)/d\ \le U_{10}(v)=\frac{V}{v}\,(p L^{36})^p .\qquad}
$$
In particular
$$
 \limsup_{v\uparrow1}\frac{\log(T/d)}{p\log p}\le 1 .
$$
Round 2 had 2 on the right. This is an **upper** bound only. It leaves the polynomial question and C1 open. The threshold in $p$ and absolute constants in intermediate $O$ estimates are **not computed**. [Round 2](02-upper.md) gives an explicit bound without a threshold. Natural logs are used throughout.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs [round 7](07-lower.md) |
| $v\uparrow1$ | $\liminf (1-v)^2 T/d\ge1/J(1)$ | also $U_{10}$ for sufficiently large $p$ | PROVED |
| $0<v\le1/2$ | first row | also $U_8$ and [the two slow-speed bounds](00-baseline.md) in their ranges | PROVED and QUOTED |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED |
| Collinear survivors by $10^{-12}dP\log P$, $P=1/(1-v)$ | $T_{\rm path}/(dP^2)\to\infty$ | none used | PROVED [round 9](09-lower.md) |

## HEURISTIC selection and tests

1. The nonuniform analytic estimates after the short turn of round 2 lose $1/p$ only near **two** specific angles (85%). The near-transition equation is a high power. More singular values in the middle would defeat this and obstruct a local remedy.
2. A run at speed $V$ toward each of those angles, with waits and retreats, makes the tube wider than a fixed inverse power of $\log p$ (65%). An almost axial bearing can be magnified exponentially. If angular order is lost or new singularities approach at power speed the argument fails. This targets replacing $2p\log p$ by $p\log p+O(p\log\log p)$.
3. This method alone gives an absolute tube in the final graph variable (10%). A genuine high power of that variable enters the last run even with a wide input tube. The residual test of round 4 weighs against this way of proving C1.
4. Preserving the first contact's high-order tangency at one end cancels the last root substitution (25%). The order there is $2p-1$. The opposite end has a different singularity, which would have to be removed independently. A solution could target C1.

The first two are the chosen approach. A wait alone adds the same radius to all labels and does not separate bearings. A direct straight approach at unit speed can lose the central label. The intermediate runs here have speed exactly $V$, so ranges cannot decrease. The angular estimates are needed on full arcs, including limiting endpoints. Sampling a finite list would not suffice. Neither a circular chase nor a statement about rigidity of arbitrary paths is used. The method is optimized near one and does not improve the slow result.

## PROVED · The path and notation

Take $d=1$ and target speed $V$. Use the first three legs of [round 2](02-upper.md) unchanged. We insert the following four runs with preceding waits. In each row wait $W/V$ and denote the radius just **after** that wait by $P_0$. Angles below are signed half-angle tangents, on the indicated axis.

| Run | $W$ | Heading | Duration |
|---|---:|---|---:|
| 1 | $p^{20}$ | mark $+c$ defined below | $10WL/V$ |
| 2 | $p^{40}$ | opposite to run 1 | $Wp^2/(2V)$ |
| 3 | $p^{60}$ | current bearing of the transported mark $-c$ | $10WL/V$ |
| 4 | $p^{80}$ | opposite to run 3 | $WF/(2V)$ |

Here $F=(p L^{34})^p$. All four runs have speed $V$. Then run at speed 1 toward the limiting negative endpoint, and use the analytic sweep. The calculations in [part B](10b-runs.md) specify both the final orientation and the scales. The marks are computed from the front before observations, simply by running the point equations for those parameters.

We use the following local description. A signed half-angle tangent is $\beta y$, $y\in I$ a bounded real interval. For a finite set $A\subset I$ put
$$
 \Delta_A(y)=\min(1,p^{-1}+\operatorname{dist}(y,A)),\qquad
 \Delta_\varnothing=1 .
$$
With exponent $k$ the required analytic discs about each real center $y$ have radius $L^{-k}\Delta_A(y)$. A bound on the radius function means a modulus bound on all these complex discs. Choices on overlapping discs agree since each describes the same real-analytic graph along $I$. More explicitly, real local inverses agree with the graph on a neighborhood by strict monotonicity, hence on the whole real intersection with $I$ by the identity theorem. Two overlapping discs with centers in $I$ intersect on a real subinterval of $I$. All discs can be taken open.

### The two marks

Retain the notation of (2.3), with $n=2p-1$,
$$
 \phi_n(y)=y e^{y^2/(2n)},\quad B(x,r)=x e^{x^2/(2n)+5(1+x^2/n)/(20+r)},
 \qquad \phi_n(c)=B(1,1).
$$
The new coordinates after the three legs are $y\in I=[-Y,Y]$, $\beta=1/\sqrt n$, radius $P_3(y)$. We claim the disc property for $A=\{-c,c\}$, $k=3$, with $|P_3|\le p^2$. Both marks are separated from one another and from both endpoints by positive absolute constants for large $p$. Indeed $c\to e^{5/21}$ and $Y\to e^{5/20}$. They are on the real graph.

Here is the proof of the variable disc size, improving the uniform $10^{-12}/p$ available in round 2. By symmetry take $x\ge0$. Recall
$$
 w=1-x^2=2p z^n,\qquad
 r=\frac{z(1-w/(2p))}{1-w+(1-1/(2p))zw}.
$$
All local estimates below have absolute constants. If $w\ge1/p$, use the disc in $x$ of radius $w/100$. The complex value of $1-x^2$ there differs from the central $w$ by at most $.03w$. Therefore $z=((1-x^2)/(2p))^{1/n}$ is analytic on the disc with $z=1+O(L/p)$, $z'=O(1/(p w))$. The denominator is $1+O(L/p)$, $r=1+O(L/p)$, and direct differentiation gives $r'=O(1)$. Thus $B$ has bounded derivative. Its real derivative is at least 1 by the monotonicity calculation of (2.3), since $dr/dx\le0$. The local inverse estimate of round 2 gives a disc in $y$ of radius at least $c_0 w$ with $c_0>0$ absolute, using bounded $\phi_n'$ on a fixed neighborhood. On it (2.3) gives $P_3=O(p)$. This is enough since $|y-c|=O(w+L/p)=O(Lw)$ at the center.

For $w<1/p$ and $1-z\le 10L/p$, $|y-c|=O(L/p)$, so the uniform estimate of round 2 suffices for large $p$. For the remaining case let $d_0=1-z>10L/p$ and take a disc in $z$ of radius $d_0/4$. Then $|z_{\rm complex}|\le1-3d_0/4$ and both $2p z_{\rm complex}^n$ and its derivative are $O(p^{-5})$. Hence $x=\sqrt{1-2p z^n}$ is analytic near 1, $r=z+O(p^{-5})$, $r'=1+O(p^{-5})$. On this disc $B(x,r)$ has bounded derivative and its derivative at the center has magnitude bounded below by an absolute constant since $|B_r|\ge 2.5/441$ there and $x'=O(p^{-5})$. The same local inversion gives a disc of radius at least $c_1 d_0$ in $y$. Use $|y-c|=O(d_0)$ and (2.3) again. These three cases prove the claim without requiring information about the nearest complex singularity itself.

The [four extra runs and final landing](10b-runs.md) complete the proof.
