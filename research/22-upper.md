# Round 22 · An angular change adapted to both ends

**PROVED by analysis.** For $P=1/(1-v),\ p=\lceil P\rceil,\ V=1-1/p$, and sufficiently large $p$,
$$
 \boxed{T(v)/d\le U_{22}:=\frac Vv(C\log p)^p .}\tag{22.1}
$$
The constant $C$ and threshold are absolute and not computed. This removes $(\log\log p)^p$ from (20.1), up to an absolute exponential factor. In particular $\log(T(v)/d)\le P\log\log P+O(P)$. C1 remains open.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$ | PROVED with QUOTED input G1 in [round 21](21-lower.md) |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| $v\uparrow1$ | liminf of $(1-v)^2 T/d$ strictly above 15.71 | $U_{22}$ | PROVED [round 19](19-lower.md) and here |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

## HEURISTIC selection and tests

1. A rational change of angular coordinate will remove the remaining $\log\log p$ in the **base**, 85%. After the second operation of round 12 the region of smallest available width is close to one end. A long region with the same small width would refute the proposed mechanism. This would give (22.1), provided one can implement the change.
2. Two spiral choices can synthesize the square and reciprocal at polynomial cost on a positive interval with aspect ratio polynomial in $\log p$, 80%. The eigenvalue ratio is continuous, but positivity of the branch and the projection at the sink are essential tests.
3. A small angular flow will implement the missing square root on a growing domain, 75%. The short pairs of round 14 give trigonometric polynomials. A blowup before time 1 even on a required complex disc would defeat this implementation.
4. A single power from a spiral suffices in place of the rational change, 20%. A power that magnifies the compressed region may consume too much normalized span. This provides a simpler test case.

All motions in this stage have speed at most $V$. The claims concern an entire interval, including open ends, so testing a fixed number of labels would miss the relevant loss of width. Under space-time scaling every duration scales with $d$. At low speeds use the earlier constructions. The rotations of the axes below are changes of heading or coordinate convention. None requires instantaneous displacement.

## PROVED · The path and the width estimate

Use $d=1$ and speed parameter $V$ until the final dilation. Write $L=\log p$. Use the first three legs of [round 2](02-upper.md), then **only the first two** operations of [round 12](12b-scales.md) with exactly the waits and retreats in its table. In the notation there, the normalized signed tangent $y_2$ lies in an interval $I\subset[-2,2]$ of length bounded below by a positive absolute constant. Let $c_3=\max I$, $t=c_3-y_2+1/L$ and $h=|y_1-c_2|$. For the bound on the available local analytic radius, write
$$
 D(t)=\frac{\epsilon}{L(1+Lh)}
$$
with a sufficiently small absolute constant $0<\epsilon<10^{-4}$. By (12.6) and the following estimates the incoming physical radius is holomorphic with modulus bounded by $p^{140}$ on each disc of this radius. In particular $D(t)\le t/1000$. If $y_1\le c_2$, then $h=O(1/L)$. For $y_1>c_2$ and $h>1/L$ one has $t\le C_1(1+\log(4/h))/L$.

On these discs use the actual path of [part 22A](22a-change.md), starting with $B=p^{140}$. In the last coordinate it gives the new normalized tangent
$$
 \widetilde G(t)=G(t)+O(L^{-90}),\qquad
 G(t)=\tfrac14(t-1/(Lt)).
$$
Its range function in the old parameter is holomorphic with modulus bounded by $\exp(L^{902})$ for large $p$. We claim
$$
 G'(t) D(t) \ \ge\ c/L . \tag{22.5}
$$
If $h=O(1/L)$ this follows from $G'(t)\ge 1/4$. Otherwise
$$
 G'(t)=\tfrac14(1+1/(Lt^2))
 \ \ge\ \frac{L}{4C_1^2(1+\log(4/h))^2}
 \ \ge\ c_2 Lh
$$
since $h(1+\log(4/h))^2$ is bounded for $0<h\le4$. This proves (22.5).

On the concentric half disc the derivative of the holomorphic error is $O(L^{-90}/D(t))=O(L^{-88})$ by Cauchy's estimate. Also $|G'(z)-G'(t)|\le .01G'(t)$ on this half disc, using $D(t)\le t/1000$ in the explicit derivative. Hence $\operatorname{Re}\widetilde G'(z)\ge G'(t)/2$. Integration on segments proves injectivity and gives a distance at least $G'(t)D(t)/4$ from the center image to the image of the boundary of the half disc. The inverse therefore exists on discs of radius $c_3'/L$ with some fixed $c_3'>0$ by the argument principle. Along the real line the function is strictly increasing, so the inverse branches, and the transported radius functions, agree where the discs overlap. Indeed the real intersection contains a subinterval between their centers when the centers differ. Equal centers use the same germ. This gives a single holomorphic radius function on the resulting tube.

Here $-1/4\le G(t)\le 5/4$, and $\widetilde G'(t)\ge1/8$. Thus the new interval is in $[-2,2]$ and has length bounded below by a fixed positive constant. Apply [part 20B](20b-iteration.md) starting at its choice of tangent $-4/p$ with this new interval, $\Delta=1/L,\ B_0=\exp(L^{902})$, and $F=(C_* L)^p$. For specificity use its rule for choosing $C_*,j$ with $\rho=2^{-j}/L$. Its proof requires a tube of size at least a constant times $\Delta$, $\Delta\to0$, $p^{-c}/\Delta\to0$ for every $c>0$, and an initial time and radius bound of size $\exp(O(p))$. These all hold, since $L^{902}=o(p)$. The sum of the spiral costs is still at most $\exp(O(p))$. The landing and real sweep estimate now reads
$$
 (C_2p^2/F)(C_3 L)^{p+1}\le C_0^{-p}
$$
for a sufficiently large fixed $C_*$. This is the only place in the final stage where the improved width changes the physical deadline. The setup costs at most $\exp(O(p))$ and the final time is at most $\exp(O(p))F$. Dilate by $V/v$ in time and by $d$ in space and time, proving (22.1).

The approximate change (22.4) is used solely to prove estimates on the **actual** physical graph. The prescribed sweep uses the actual graph with its cutoff, and its zero range at each capture is exact. After the first straight hit, no new leg here can hit an additional label before the final approach, since nonzero ranges cannot decrease at the speeds used. The final approach and the exact sweep use the real paths specified in [part 20B](20b-iteration.md) and [part 18A](18a-real.md). All controls are predetermined, even for limiting labels of the arc.

## Checks and failures

* **REFUTED** for the displayed width model, any single fixed exponent $a$ using a normalized affine transformation of $t^a$. To cover the long positive portion of the interval with derivative bounded below away from zero one needs $a>0$ (for $a<0$ normalizing to bounded span forces the multiplier to tend to zero). For $a>0$ and $t$ comparable to $1/L$, its normalized derivative is at most $O(L^{1-a})$, whereas $D(t)$ may be of order $L^{-2}$ there. A normalized logarithm also loses a factor $\log L$ on the long portion. These are failures of those width estimates. No lower bound for general controls follows.
* A small uniform error on the real interval would not suffice. The holomorphic error is controlled before inversion and its derivative after halving the local discs. The time $1$ cubic flow has singularities at $\pm1$. The explicit sector calculation (22.3) keeps the inputs at least $c/L$ away in modulus.
* The bound $\exp(O(L^{901}))$ can be extremely large at any practical value of $p$. This proof gives no new moderate-speed numerical estimate.

## HEURISTIC ranking after proof

1. $T/(dP^2)\to\infty$, 70%. The duplicate arms in the quadratic limit must eventually have distinct time assignments. A quadratic trajectory family would refute the conjecture. This would increase the order of the lower bound.
2. C1, $\log(T/d)\le CP$, 60%. A uniformly regular incoming coordinate would suffice. A necessary diverging factor in the logarithm would refute it.
3. A coefficient strictly above 16 in the quadratic lower bound, 65%. Extra information from the late range dynamics could strengthen the reversal price. A family below 16 would refute it.
4. C3, $T/d\ge cP^3$, 40%. The main issue is to keep a quantitative obstruction under growing budgets. A subcubic upper bound would rule this out.
5. C2, $\log(T/d)=\Theta(P)$, 30%. The high order in the sweep suggests one possible source of such a scale. A polynomial construction or a superexponential obstruction would refute it.

**Most important missing lemma.** Find a mechanism for separating the two departing arcs with constrained integrated range growth, or prove that doing this has cost diverging relative to $P^2$. The next lower round tests how long a transverse separation can remain hidden by alignment.
