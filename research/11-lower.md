# Round 11 · Charging both sides of the circle at their times of departure

**PROVED.** Let $f=f_1$ be the function of [round 3](03-lower.md) evaluated at parameter 1, and $F=f(-1)=e^{\pi/\sqrt3}$. Define
$$
 a(y)=f(y)-yf'(y),\qquad u(y)=-f'(y),\qquad j(y)=(F-a(y)-u(y))/2.
$$
There is a unique $y_0\in(m(1),1)$ satisfying
$$
 x_0=\frac{2y_0}{1+y_0},\qquad \frac{j(y_0)}{a(y_0)}=\sqrt{1-x_0^2}.
$$
Then
$$
 \boxed{\quad \liminf_{v\uparrow1}\frac{(1-v)^2T(v)}d
 \ \ge\ C_{11}=\frac{4F\,(y_0F+f(y_0))}{(1+y_0)f(-x_0)} .\quad}
$$
**NUMERICAL** evaluation gives $y_0\simeq.770164363$, $x_0\simeq.870161414$ and $C_{11}\simeq13.80205843$. The formula defines the proved constant. In particular the earlier leading coefficient of about $6.51$ is more than doubled. No finite-speed threshold for a given fraction of $C_{11}$ is computed.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs of [round 7](07-lower.md) |
| $v\uparrow1$ | $(C_{11}-o(1))P^2$, $P=1/(1-v)$ | $U_{10}$ for sufficiently large $p=\lceil P\rceil$ | PROVED here and [round 10](10-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| $0<v\le1/2$ | first row | also $U_8$ and [the smaller quoted bounds](00-baseline.md) in their ranges | PROVED and QUOTED |
| $v=1/2$ | $D_{\rm pow}\simeq33.195803$ | $11\,520\,000$ | PROVED, lower decimal NUMERICAL |
| Collinearity by $10^{-12}dP\log P$ | $T_{\rm path}/(dP^2)\to\infty$ | none used | PROVED [round 9](09-lower.md) |

## HEURISTIC selection and tests

1. Asymptotic pre-hit front length at least $4dP$ under a quadratic budget (90%). The departing labels move at nearly twice unit speed relative to Harry. Tiny oscillations near the reference could conceal their contribution. Two sides should double the hull-based growth term.
2. A new radial term can be carried from each short interval to a common time by the signed cost (80%). A reversal of the true order of hits tests the choice of sign. This could improve $4c(1)$.
3. One can charge exactly $2(1+F)$ in the leading coefficient using only the affine length and radial estimates (25%). A material tangent that rotates enough before the common observation time would invalidate a pointwise attempt. This would give about $14.27$.
4. A long near-alignment cannot unfold two copies of an entire interval (50%). A direction-changing pulse between two quiet periods is a serious test. This could yield a superquadratic result, but a proof must survive arbitrarily many such pulses.

The first two use no convergence of derivatives of Harry. At a straight start the two sides of the old front have precisely the order of length predicted here. At fixed small $v$ the moving windows used in the proof are unavailable, so this yields no slow-speed improvement. Two or three targets provide no ordered arcs on which to add the costs. The proof permits waiting, circular movement and oscillation. We leave the fourth problem open and complete the first two.

## PROVED · A bound on every material partition

In the proof take $d=1$. At parameter $v$, append a subscript $v$ to the weights. Fix $m(v)<y<1$, and write $a=a_v(y)$, $j=j_v(y)$, $k=(F_v-a+u_v(y))/2$, so $a>0$, $j>0$, $k\le a+j$. Let $t$ be before the first hit $t_*$ and $\Gamma$ the material front there. Denote by $L$ its length and by $V_r$ the variation of its range function in **one circuit**. Then
$$
 (1-v)(T_{\rm path}-t_*)\ge aL+jV_r . \tag{11.1}
$$
This strengthens the step in [round 7](07-lower.md) where only the total radial excursion was retained. To check it, in the [chronological interpolation of round 3](03-lower.md) apply $f_v(q)\ge a+j|q|-kq$, refining a common partition for both length and scalar variation. The scalar interpolation has at least as many preimages of almost every level as the range function on the circle: each material value comes from a different point and different hit time. The count for the circle is even or infinite a.e. The scalar variation is therefore at least $V_r$ plus the absolute endpoint change by the real crossing proof there. Length has the analogous endpoint chord gain. This pays the $k$ term. In particular any collection of intervals disjoint in their interiors in the material circle may be charged at the same time $t$ by summing
$$
 a D(t)+j|\rho_2(t)-\rho_1(t)|
$$
over their endpoint pairs. No continuity of the order of hits is implied by, or needed for, this application.

For a single pair, choose an arbitrary orientation, put $q=(\rho_2-\rho_1)/D$ and let $s<t$. The calculation of (3.1) gives
$$
 D(t) f_v(q(t))\ge D(s) f_v(q(s))
$$
**even when that orientation is opposite to actual hit order**. This step uses only the differential inequality while both are alive. It follows that
$$
 aD(t)+j|\rho_2(t)-\rho_1(t)|\ge
 M_v(y)D(s) f_v(q(s)),\qquad
 M_v(y)=\min_{0\le x\le1}\frac{a+jx}{f_v(-x)}. \tag{11.2}
$$
Indeed $f_v$ decreases, so $f_v(q(t))\le f_v(-|q(t)|)$. This order-free propagation lets each pair use a different start time. Lean checks it in [Transfer.lean](lean/Snitch/Transfer.lean), with an interior minimizer.

## PROVED · A grid of separate departure times

If the liminf in the theorem is infinite there is nothing to prove. Otherwise take a sequence of successful paths along which $P\to\infty$ and $T_{\rm path}/P^2$ tends to that liminf, bounded by a fixed $K$. The infimum can be approximated in this argument, with no reliance on an optimizer.

Choose **any** fixed $0<\alpha<\beta<1$. Use the departure threshold construction of [round 9, part A](09-lower.md) on $[\alpha,\beta]$ with $h=P^{1/10}$. Only the argument through (9.2) is required. Here are the details of adapting its constants. The range floor through $\beta P+h$ is $(1-\beta)/2$ for large $P$ by closing. The upper bound $K$ on the first-hit reference and its energy bound $2K$ are unchanged. In the small-range observation take the complex-disc radius $(1-\beta)/1000$, steps one fifth as large, and continue to real radius $(1-\beta)/4$. The real trajectory starting at radius $1+o(1)$ retains the required margin to justify every step. The first high label at $\alpha P$ can be taken at range at least $v\alpha P/\pi$ by G1 and therefore stays above any fixed threshold until $\beta P$. The Fubini and quiet-window estimates hold with constants depending on $\alpha,\beta,K$, not computed.

The result is one nondecreasing list of labels along each of the two arcs from the high point to the reference, indexed by $s\in[\alpha,\beta]$. On a common set of measure $\beta-\alpha-o(1)$, each indexed label has range $(2+o(1))h$ at $Ps+h$, uniformly. For an index $s'\ge s+h/P$ its label is still at bounded range at that same time, by monotonicity of $\rho(t)+t/P$ and the fixed bounded threshold.

Choose good points $s_1<\cdots<s_N$ in $[\alpha,\beta-h/P]$ spaced at least $h/P$ with $N\ge(\beta-\alpha-o(1))P/h$ by the translated grid argument of round 9. On both branches, the intervals between consecutive selected labels are disjoint in their interiors. Their labels are distinct by the range comparison. Orient each pair in **increasing departure time**. At physical time $t_i=Ps_i+h\le\beta P$,
$$
 D(t_i)=(2+o(1))h,\qquad q(t_i)=-1+o(1)
$$
by the two range bounds and the triangle inequalities. The errors are uniform in the chosen grid and the two branches. This alone gives $L(\beta P)\ge(4(\beta-\alpha)-o(1))P$ by noncontraction. For the sharper estimate use (11.1) at $\beta P$ and (11.2) on the $2(N-1)$ pairs from their respective $t_i$. It follows that for any fixed $m(1)<y<1$,
$$
 \liminf_{v\uparrow1}\frac{T}{P^2}\ge
 4(\beta-\alpha) F M_1(y).
$$
Here $m(v)\to m(1)$, $f_v\to f$ uniformly and $M_v\to M_1$ by compactness and the explicit formulas. Take $\alpha\downarrow0$ and $\beta\uparrow1$ **after** this limit. No estimates uniform at a vanishing range floor are being asserted.

## PROVED · Optimizing this family

Use parameter 1 only for evaluating the following functions. For $m(1)<y<1$ the derivative of $(a+jx)/f(-x)$ has the sign of
$$
 j-a\sqrt{1-x^2}.
$$
So the minimizing $x$ is $\sqrt{1-(j/a)^2}$ when $j<a$, and 0 otherwise. Now $a'=-yf''(y)<0$ and $j'=(1+y)f''(y)/2>0$. The ratio $j/a$ increases from 0, while $\sqrt{1-(2y/(1+y))^2}$ decreases to zero. This proves the stated uniqueness. When the minimizer is interior, differentiation of the minimized value in $y$ has sign $-y+(1+y)x/2$. The sign changes from positive to negative at $y_0$. For a minimizer at zero the value decreases with $a$ as $y$ increases. Thus the largest member is $4F M_1(y_0)$. Substitute $a+j x_0=(y_0 F+f(y_0))/(1+y_0)$ to obtain $C_{11}$ and restore $d$ by scaling.

**Checks and limitations.** The angular orientation used in (11.2) is deliberately independent of capture order. Applying the *deadline* part of (3.1) in that orientation would be invalid. Crossing counts in (11.1) concern the actual earlier front. Projecting a chord of the chronological extension onto its true distance function could introduce spurious extrema, so we use the linearly interpolated radial data as in round 3. The proof does not assume the trajectory after $t_*$ is smooth or that the material intervals will be swept consecutively.

**REFUTED for this one-parameter method.** It does not yield $2(1+F)$: the unique optimum is interior and $a(y)+j(y)$ is strictly increasing to $(1+F)/2$, while $M_1(y)\le(a(y)+j(y))/F$. This does not rule out that larger coefficient by another method.

## HEURISTIC ranking and next step

1. $T/(dP^2)\to\infty$ for every sequence of speeds approaching one, 70%. Exact collinearity fails early by round 9. A quadratic construction that unfolds two neighboring arcs at very late times would refute the conjecture.
2. C1, $\log(T/d)\le CP$, 50%. A landing compatible with the full noncircular residual could do it. A superexponential lower bound refutes it.
3. C3, $T/d\ge cP^3$, 40%. One must overcome losses depending on the assumed budget $K$. A subcubic strategy refutes it.
4. C2, $\log(T/d)=\Theta(P)$, 25%. Both a polynomial strategy and a faster-than-exponential lower bound refute it.
5. An upper bound $\log(T/d)\le p\log p+O(p)$, 60%. This needs more control of the angular reparametrization than round 10 supplies. A positive unavoidable second term of order $p\log\log p$ would refute it.

**Most important missing lemma.** Quantify the instability of a continuum of distinct radii when two sides of a departing arc have to be unfolded. An integrated estimate using the radial order at several quiet times may be stronger than the single-time estimate here. The next round returns to the upper bound.
