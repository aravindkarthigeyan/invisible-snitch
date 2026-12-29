# Round 23 · Three labels force a leading lower coefficient above 16

**PROVED by analysis and exact finite certificates.** For $P=1/(1-v)$,
$$
 \boxed{\qquad \liminf_{v\uparrow1}\frac{T(v)}{dP^2}>16.04 . \qquad}\tag{23.1}
$$
This strictly improves the coefficient $15.71$ of [round 19](19-lower.md). No speed threshold is computed. No regularity of the heading beyond the original speed bound is imposed.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$ | PROVED with QUOTED input G1 in [round 21](21-lower.md) |
| $v\uparrow1$ | liminf after multiplication by $(1-v)^2$ above $16.04$ | $(V/v)(C\log p)^p$ | PROVED here and [round 22](22-upper.md) |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

## HEURISTIC selection and attempted refutations

1. The separation of the two occurrences of each limiting departure is too small for any quadratic budget, 65%. This would prove superquadratic growth. A curve tangent to an aligned family can give a very thin indentation, and long quiet periods allow growth of such a separation. No general contradiction follows from the present estimates.
2. A common reciprocal-range integral cannot be constant across all the departures undergoing a single change of order, 55%. On one fixed ray the integral is strictly decreasing with radius. Several previous order changes could destroy this monotonicity. This was a potential mechanism for the first claim.
3. A third target can be chosen so the earlier crossings below a large final drop constrain the turn making that drop possible, 80%. A jump in chronological order or a third target caught before that turn tests the selection. This could raise the leading coefficient.
4. The resulting angular estimate suffices for a coefficient above $16$, 55%. An efficient reversal can keep the two ranges equal while the targets are antipodal. The angle estimates have to include passage through that configuration.

The third target is used only after a common observation time. Two targets alone have no preceding crossing charge. Three alone need not give a macroscopic interval of ranges, consistently with [round 4](04-upper.md). The angular calculation minimizes over all velocities in the closed disk. A circle, a straight run, a wait and arbitrary changes between them are therefore included. The numerical choices of the angular weights are tested in the limiting high-speed regime. They give no claim at $v=0$.

## PROVED · Late observations with common bearing

Use $d=1$. Suppose the liminf in (23.1) were at most $16.04$. Choose successful paths approaching it, allowing errors tending to zero after division by $P^2$. Use a fixed budget $KP^2$ throughout with $K>17$.

We can pass to a subsequence on which there are observation times $t$ and selected families of then surviving labels with these properties.

* A measurable set of ranges of length $L$ occurs at least twice among distinct selected labels, with $L/P\to2$.
* At the common time $t$ the supremum of differences of their unit bearings tends to zero.

Here are details strengthening the observation of [round 15](15-lower.md) to include the second assertion. Temporarily fix the losses at the ends and in the measure estimate there. The proof gives finitely many compact material subarcs with ranges at least $2cP$ at $\beta P$ for a fixed $c>0$. A finite list of endpoint pairs brackets open intervals covering the compact set of twice-counted ranges in the limit. After a sufficiently large fixed $M_0$ these brackets persist at every limiting time $M\ge M_0$, with positive margins, since each of the finitely many limiting ranges converges. For every fixed $B_*>0$, uniform convergence of the finitely many endpoint trajectories on $[M_0,M_0+B_*]$ in the scaling by $P$ gives the same strict brackets there along the sequence. Throughout this interval all labels in the selected subarcs have scaled ranges at least $c$, by closing and survival, and at most $K$ by closing at their own hits.

For clarity the next paragraph uses time and distance divided by $P$. For each selected label the energy $\int |u-e|^2$ over this interval is at most $2(K+B_*/P)$ by the range equation. Fix a reference label with bearing $e_0$. For any prescribed bearing accuracy choose a large block length $B_1$, then a large number of such disjoint blocks with total length $B_*$. For all large indices the energy on the entire interval is at most $2(K+1)$. One block has reference energy as small as desired. Each separate label has some point there with $|e-e_0|^2\le8(K+1)/B_1$. To move this comparison back to the **same** left endpoint, put $C=e\cdot e_0$. Differentiation of the unit vectors gives
$$
 C'\le -(1-C^2)/r+|u-e_0|\sqrt{1-C^2}(1/r+1/r_0)
 \le \frac{K}{c^2}|u-e_0|^2 .
$$
The last estimate follows by completing the square. Thus the whole family is as aligned as desired at that left endpoint, using only a finite $B_*$ depending on the fixed losses and accuracy. The brackets still give two preimages of every required range there.

Now let the losses and the bearing tolerance tend to zero by a diagonal choice. Trim the sets of levels to length at most $2P$ if needed. The brackets and common alignment hold for the same selected family at each index. This proves the two assertions. It makes no assumption about how large a fraction of the entire deadline has elapsed uniformly in this diagonal choice.

## PROVED · Choosing the three hits

Use the ranges of the selected family at time $t$ as a function of their subsequent first-hit times. The function extends continuously to the compact closure of these times and linearly across gaps, with initial value zero added at $t$, as in [round 17](17-lower.md). Use the clock $(1-v)(\tau-t)$. Let $M$ be the maximum of the function on the closed time set, $a$ its time there, and $M-\Delta$ the minimum from $a$ onwards, at some time $b$. Put $F_*=6.1336$, so $F_v>F_*$ eventually by [round 19](19-lower.md). Write $B_*'=(1-v)(T_{\rm path}-t)$. We have
$$
 M\ge L,\quad B_*'/L\le8.02+o(1),\quad
 a\ge M+(1+F_*)(L-\Delta)_+ . \tag{23.10}
$$
The last inequality is (19.5), from all double levels below $M-\Delta$.

Two further uses of the two-target inequality (19.3), verified in [part B](23b-certificate.md), give for $\Delta>0$
$$
 b-a\ \ge\ g_c\Delta-c(a-M),\qquad
 (c,g_c)=(.015,6.529),\ (.07,7.160). \tag{23.11}
$$
Indeed approximate the two closed-set points by actual hits in the same order and use the radial minorant there. Both times are in the unextended closed set of observations. If $\Delta\ge L$, the second pair gives $B_*'\ge M+7.160L$, impossible eventually. The case $\Delta=0$ contradicts (23.10). More precisely $b-a\ge F_*\Delta$ by (15.3), so (23.10) gives $\Delta/L\ge.1136-o(1)$.

Write
$$
 x=L/\Delta,\qquad W=(b-a)/\Delta,\qquad
 e=\frac{a-M-(1+F_*)(L-\Delta)}{\Delta}.
$$
These are bounded, $x>1$, $e\ge0$. Then
$$
 \begin{split}
 W+e &\le 7.1336-.1136x+o(1),\\
 W&\ge g_c-c\big(7.1336(x-1)+e\big). \tag{23.12}
 \end{split}
$$
From $c=.015$ we get $.985e\le .497596-.006596 x+o(1)$, so $\limsup e<.5$. From $c=.07$,
$$
 .93e\le -.525752+.385752x+o(1).
$$
Thus $x\ge 1.36-o(1)$, $\limsup W<7$. Finally $W\ge F_v>F_*$, so $\log u\le u-1$ gives
$$
 \begin{split}
 e+5\log(W/F_v)
 &\le e+.82(W-F_*)\\
 &\le .82(1-.1136x)+\frac{.18}{.93}(-.525752+.385752x)+o(1)\\
 &\le .71+o(1). \tag{23.13}
 \end{split}
$$

To get the third label let $a_k$ be the **last** point on the closed set before $a$ at which the observed range is at most $M-\Delta$, and let its value be $Y$. This point exists, since $L-\Delta>0$ and every double level strictly below $M-\Delta$ must occur twice before $a$. The point is strictly before $a$ by continuity. Both occurrences of every such level precede or coincide with $a_k$. Up to $a_k$ the net upward variation is $Y$. The downward variation is at least $L-\Delta$ by the downward crossing proof of (15.2), using the two preimages and ignoring countably many exceptional levels. The slopes of the chronological interpolation thus imply
$$
 a_k\ge Y+(1+F_*)(L-\Delta),\qquad
 a-a_k\le M-Y+e\Delta,\qquad M-Y\ge\Delta . \tag{23.14}
$$
In particular the two earlier occurrences are charged only up to $a_k$.

Choose actual labels $k,i,j$ whose hit times approximate $a_k,a,b$ arbitrarily closely, in the indicated order. Choose errors in the clock and the three observed ranges of size $o(\Delta)$ using continuity on the closed set. Their earlier surviving ranges need not have positive minima uniform in the diagonal sequence. The errors can be chosen separately at each index. The selected labels have
$$
 \Delta'=r_i(t)-r_j(t)=\Delta+o(\Delta),\qquad
 |S_i(t)-S_k(t)|\ge M-Y-o(\Delta).
$$
Also $q(t)=(r_j(t)-r_i(t))/|S_i(t)-S_j(t)|\to-1$. Indeed their ranges are at most $KP$, $\Delta$ is bounded below by a positive multiple of $P$, and the common bearing error tends to zero. Use $D^2-(r_i-r_j)^2=r_ir_j|e_i-e_j|^2$.

## PROVED · The contradiction

Reset the observation time to zero and divide both space and time by $\Delta'$. This is exactly the setup of [part A](23a-turn.md). Its $W$ is the present $W+o(1)$, and its $E$ is at most $e+o(1)$ by (23.14). Its $A(0)$ is at least $1-o(1)$, and $(1-v)\tau_i$ is bounded in these units by the normalized deadline and $\Delta'\gtrsim P$. The three-target inequality (23.2) now contradicts (23.13). This rules out a liminf at most $16.04$, proving (23.1).

The turn estimate uses the direction of the chord from $k$ to $i$ until $k$ is caught, then the actual bearing of $i$. It charges the rotation of this direction against the available slack in (23.14). See [the complete analytic estimate](23a-turn.md), [the reduction of its scalar inequalities](23b-certificate.md), [the interval certificate](certificates/turn23.rs) and [the extra two-target prices](certificates/prices23.py). All three labels are chosen using the completed path. This is permissible for a lower bound on every path.

## Checks and failures

* **Abandoned** as a universal proof, matching the opening of the two arms to a common reciprocal-range integral. No lower estimate on their thickness in the presence of a tangent indentation was established. An integrated length bound for a straight path cannot provide this missing inequality.
* **REFUTED** as a geometric shortcut, assuming that $-1<q<1$ fixes the sign of the angle between $N$ and $e_i$. Two targets on opposite rays have $|q|<1$ and the sign can flip there. The last-antipode cut in part A, including the boundary certificate in part B, is essential.
* A second geometric check is that the angular velocity of $N$ in the new clock contains $\sqrt{1-t_0^2}$, which vanishes for antipodal bearings. The cost bound for the earlier chord uses an inequality for its sine. Replacing it by equality would omit a nonnegative square. The final certificate and derivation use the corrected formulas.
* There is no hypothesis of an unbroken order of captures along a material arc. An interpolated time inside a gap is never used as an actual hit. All derivative estimates are made before the applicable contact, with continuous extensions at the switch.

## HEURISTIC ranking

1. $T/(dP^2)\to\infty$, 70%. Many different range levels might constrain a turn much more severely than the one witness used here. A quadratic construction refutes it.
2. C1, $\log(T/d)\le CP$, 60%. A sweep allowing a variable analytic width or a different opening could remove the remaining $\log\log P$. An unavoidable factor diverging above $P$ in the logarithm refutes it.
3. A coefficient above 17 for the quadratic lower bound, 50%. More than one preceding chord could improve the price of an efficient reversal. An example below 17 refutes it.
4. C3, a universal cubic lower bound, 40%. The present three-label charge is finite in the limiting speed. A subcubic construction would refute C3.
5. C2, $\log(T/d)=\Theta(P)$, 30%. A polynomial construction or a necessary superexponential time would refute it.

**Most important missing lemma.** Exclude a bounded-cost simultaneous change of order across a positive interval of duplicate departures. The next upper round investigates whether the analytic width cost in the landing step can be paid locally.
