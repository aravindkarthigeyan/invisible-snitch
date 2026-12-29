# Round 14 · Physical iterations and a landing with relative disc radii

**PROVED, continued from [part A](14-upper.md).** Use the retiming and unit-radius reduction of [round 2](02-upper.md). Write $L=\log p$ and $n_0=\lceil L^3\rceil$. All constants implicit below are absolute and not computed. The argument uses only the limit $p\to\infty$.

## Preparing the angles

Use the first three legs of [round 2](02-upper.md) followed by the **first two** operations of [round 12](12b-scales.md), with their stated parameters. Each of these two operations uses $F_*=p^2$. The resulting half-angle tangent is $y/p$, with real $y$ in an interval $I\subset[-2,2]$ of length bounded below by a positive constant, including the limiting endpoints. Its radial function has modulus at most $p^{140}$ on all discs of radius $1/n_0$ about $I$. In fact the estimate $\delta_2\gtrsim 1/(L(1+Ld))$, $0\le d\le4$, in round 12 gives this for large $p$. There is no third operation from that round.

Wait for $W_0'/V$, $W_0'=\exp(n_0^2)$. Aim along the bearing $y=0$ at speed $V$ for $W_0'\log(p/n_0)/V$. These angular coordinates do not require a label at $y=0$. Write $g$ for the previous radius divided by $W_0'$. If $q$ is the outgoing half-angle tangent, the equal-speed formula is
$$
 q e^{q^2/2}=\frac{y}{n_0}
 \exp\left(\frac{y^2}{2p^2}+\log(p/n_0)
  \left(\frac{1+y^2/p^2}{1+g}-1\right)\right).
$$
The exponential factor is $1+O((\log p)/p^2)$ on the discs. Invert the left side near 0 by its analytic inverse. The outgoing angle is $2y/n_0+O(n_0^{-3})$ there. By Cauchy's estimate on half-sized discs its derivative is $2/n_0+O(n_0^{-2})$ there. The radius divided by $W_0'$ is $(1+g)(1+q^2)/(1+y^2/p^2)$, bounded by 2. Choose the next reference heading so the smallest real angle in its frame is $A+1/n_0$. The resulting map $x=x(y)$ takes values in $[A+1/n_0,A+12/n_0]$ since $|I|\le4$. Its derivative is between $1/n_0$ and $3/n_0$ and bounded by $3/n_0$ in modulus on the smaller discs.

## Realizing the iterations

Perform $M_0$ pairs of runs with the directions in (14.2), rotating the reference heading by $\sigma$ after each pair. Before the $i$-th individual run, $1\le i\le2M_0$, wait $W_i'/V$ with
$$
 W_i'=\exp((i+1)n_0^2).
$$
The run immediately following the wait lasts $W_i'\epsilon/V$ for an odd index and $W_i'(\epsilon+\gamma\epsilon^2)/V$ for an even one. These actual times are fixed, independent of all labels.

For every real $y$ work on a complex disc of radius $c_1/n_0$ with $c_1>0$ small. Then $x$ lies within the $c/n_0^2$ neighborhood in (14.3). All the intermediate ideal angles lie in fixed holomorphy neighborhoods for the short runs. This holds also at the half-steps by continuity. The actual initial radius in units of $W_i'$ after its wait is $1+O(e^{-n_0^2})$ there. To verify the assertion inductively, the radius at the end of each short run in those units stays bounded by a fixed constant whenever the angle is in the stated neighborhood and the starting radius is sufficiently close to 1, by analytic dependence for the short ODE. Multiplication by $W_i'/W_{i+1}'$ then gives the new error. On slightly smaller fixed neighborhoods the angle map has bounded first derivatives in both angle and radius. Consequently after $i$ steps the angle differs from the ideal one by at most $C_2^i e^{-n_0^2}$ for some fixed $C_2>1$, by iteration of the Lipschitz estimate. This also keeps the angles strictly within the required neighborhoods, closing the induction since $i=O(n_0)$. Such a bound is not inferred from a real range estimate at complex points.

Let $s(y)=B-\theta_{\rm out}(y)$ be the angular distance in this lift at the end of the pairs. The errors above, including first derivatives by Cauchy on smaller discs, are negligible compared with $e^{-C n_0}$ for any fixed $C$. Thus (14.3) gives
$$
 e^{-C n_0}\le s(y)\le e^{-c n_0},\qquad
 c n_0s(y)\le -s'(y)\le C n_0 s(y) \tag{14.4}
$$
on the real interval, and $|s(z)|\le C s(y)$ for $|z-y|\le c/n_0$. In particular $s_{\max}/s_{\min}\ge e^{c' n_0}$ by integration on $I$. The positive tangent $r=\tan(s/2)$ has the same estimates with changed constants. It is measured with the choice of transverse sign that makes $r$ positive.

There is now a **relative** complex neighborhood in $r$. Indeed on each such disc the derivative in $y$ has modulus bounded by $C n_0 r(y)$ on half the disc, and at the center it is bounded below in modulus by $c n_0 r(y)$. The local inversion estimate in [round 2](02-upper.md) gives an inverse on $|r-r(y)|\le c' r(y)$. The radius there is bounded by $C W_{2M_0}'$. Local inverses agree along the real interval by strict monotonicity and hence glue on overlaps, shrinking the fixed constant if needed. In this argument only branches meeting the real interval are used. Any overlapping discs centered there have a common real subinterval there. The inverse agrees with the real inverse wherever both are defined by continuation along that subinterval.

## The last retreat

Write $r_-\le r\le r_+$ for the positive real tangent range. Wait $W/V$ with $W=\exp((2M_0+2)n_0^2)$ and run at speed $V$ for $W F_* /(2V)$ opposite to the axis from which $r$ was measured. We shall use $F_*=(bp)^p$ with a sufficiently large fixed integer $b$. This letter is unrelated to the function $F$ of part A. On these relative discs the incoming radius after the wait is $W(1+g)$ with $|g|=O(e^{-n_0^2})$, $|g'|=O(e^{-n_0^2}/r)$ at the smaller discs about each real center $r$.

The new tangent is $\widetilde r/\sqrt{F_*}$, $\widetilde r=r/\sqrt D$, where the exact equations are
$$
 D=\frac{1+r^2}{1+g}+\frac{1-r^2(\log F_*+\log D)}{F_*},\qquad
 P_{\rm out}=WF_*+W(1+g)
 \left(1-\frac{r^2}{1+r^2}(\log F_*+\log D)\right).
$$
On the discs just obtained $D=1+o(1)$ uniformly, by Rouché around 1 or contraction there. Differentiating gives $rD'=o(1)$ and $\widetilde r'=1+o(1)$ after shrinking the relative discs by a fixed factor. These estimates use $r_+\le e^{-c n_0}$ and the derivative bound on $g$. Hence $\widetilde r$ is increasing and the images still contain discs of radius comparable to the old real center.

Change the axis to the endpoint with the **smallest** tangent. Measure the new half-angle tangent by
$$
 T=\frac{\widetilde r-\widetilde r_-}
 {\sqrt{F_*}(1+\widetilde r\,\widetilde r_-/F_*)},\qquad
 t=T/T_m,\qquad T_m=\max_{\mathbb R}T
$$
where the maximum is over the real interval under consideration. We have $T_m\asymp r_+/\sqrt{F_*}$ by (14.4). Thus the normalized incoming radius $b_0(t)=P_{\rm out}(t)/P_{\rm out}(0)$ and $\chi(t)=1/b_0(t)-1$ are holomorphic on discs about each $t\in[0,1]$ with
$$
 \text{radius }\ \ge c_3(t+\ell_0),\qquad
 \ell_0=r_-/r_+\ge e^{-C n_0},\qquad
 |b_0-1|+|\chi|\le C\,\frac{1+\log F_*}{F_*}. \tag{14.5}
$$
In fact the inverse disc in the normalized variable has radius at least a fixed multiple of $r/r_+$ by the nonvanishing derivative, and $t+\ell_0\asymp r/r_+$. Also $\chi(0)=0$, so the quotient $\chi(t)/t$ has bound $e^{O(n_0)}/F_*$ on the discs, using division outside the $c_3\ell_0/2$ disk and the maximum principle inside it.

## Why the power substitution costs only one factor of $p$ per derivative

Use the actual landing of [round 2](02a-landing.md), with
$$
 n=2p-1,\quad \Lambda=(T_m/\sqrt n)^{1/p},\qquad
 r_g=c_4/p,\quad m_g=\frac{\sqrt{r_g}}{100p\,10^p},\quad
 \eta=m_g r_g^p/1000 .
$$
Here $c_4>0$ is a sufficiently small absolute constant. We have $\Lambda=(bp)^{-1/2}\exp(O(n_0/p))$ for fixed $b$. In particular $\Lambda<1/2$ and $\Lambda^{-1}\le p$ eventually. For $z$ within $20r_g$ of any $z_0\in[0,1]$ and $|\vartheta|\le2\eta$, set $t=\sqrt{1+\vartheta}\,z^p$. This value lies in the disc of (14.5) about $t_0=z_0^p$. For $z_0\ge1/2$ use
$$
 |t-t_0|\le t_0\{(1+2\eta)e^{40 c_4}-1\}<c_3t_0
$$
with the binomial expansion for the difference. For $z_0<1/2$ both moduli are at most $2(.6)^p$, which is $o(\ell_0)$ since $n_0=o(p)$. The disks about $[0,1]$ in the landing proof all fit these tests.

In (2.5) the $\chi$ term is now $(1+T^2)\chi(t)/(\Lambda z)$. On the complex domain the right hand side has bound
$$
 4(n+1)\Lambda^n+\frac{8 e^{O(n_0)}}{F_*\,\Lambda}
 \ \le\ \frac{e^{O(n_0)}}{F_*}.
$$
Indeed $|z|^n\le2$, $|t/z|\le 4$ by decreasing $c_4$, and $\Lambda^n=T_m^2/(n\Lambda)$. The quotient is removable at zero. Choose $b>20/c_4$. Since $n_0=o(p)$ this bound is $<\eta$ eventually, and likewise the smallness tests $|b_0-1|,|T|^2\le\eta$ hold. The one-root and graph argument in [the landing proof](02a-landing.md) applies to the corresponding equation on this domain. Specifically the scaled graph length is $\ell=2p\Lambda(1+20\eta)\le3p$, it covers all the real survivors, its height is at most $10\eta$ on the tube of width $2r_g$, and the graph vanishes at its origin. The approach is at unit speed along the limiting bearing $T=0$ for time $pP_{\rm out}(0)$. The earlier condition that $p\Lambda$ be very small in round 2 was used for the final time estimate there. Only $\Lambda(1+20r_g)<1$ is required to identify the physical root here, and we use the larger length bound just given.

Now use [the exact sweep](02b-sweep.md) with $r=r_g$, which still has $3pr_g<1/10$ and all its smallness inequalities. The stop at the limiting endpoint, all orientations and the solution of the iteration specifying the sweep are computed from the original label set. There is no measurement at any intermediate time. All real pre-sweep trajectories away from the first hit stay at positive range until their first possible contact, as in round 2. The unoccupied limiting endpoints require no actual target to be present there.

If a scale-selection rule without unknown constants is preferred, search pairs of positive integers $i,b$ with $c_4=2^{-i}$ in increasing $i+b$, using $b>20/c_4$, $3c_4<1/10$. Test on the resulting normalized terminal analytic functions the domain containment for the landing, the right-side modulus $<\eta$ on its compact test domain above, the two additional smallness tests, $|z|^n\le2$, $\Lambda(1+20r_g)<1$, and $\ell\le3p$. Require holomorphy on a neighborhood of the tested compact domains. These tests specify real mathematical choices, without a claim of a decision algorithm for exact analytic functions. The proof supplies a fixed pair that works eventually, so under this rule the indices selected are bounded uniformly at large $p$.

The time up to the last wait is $\exp(O(n_0^3))$, including the polynomial preliminary path. After it the time including the exact sweep is at most $O(p^2WF_*)$ using $P_{\rm out}(0)\le 2WF_*$ and the length bound above. Since $n_0^3=o(p)$, these additional factors are eventually bounded by $2^p$ after adjusting the absolute threshold. Restoring radius and retiming by $V/v$ proves (14.1).

## Checks and limitations

* The input to the last power substitution is analytic on **relative** discs, which may be exponentially small in $n_0$ near zero. Replacing them with their common minimum before applying $z^p$ would lose the benefit. The case $z_0<1/2$ uses $n_0=o(p)$ in an essential way.
* The short-run maps in (14.2) each start from a circle of radius 1 in the ideal calculation. The actual relative errors in those starting radii and the outgoing angles were estimated before doing any inverse estimates.
* **Abandoned for C1.** Increasing $n_0$ to $p$ in this implementation incurs $\exp(O(p^3))$ preparation costs and the relative disc estimate by itself still gives only order $1/p$ in $z$. A factor $p$ in the distortion does not automatically produce a fixed analytic radius after taking a $p$-th root.
* The same proof would work with many other powers of $\log p$ in place of the cube. The choices keep the widths from round 12 ample and make the perturbation estimates elementary.

## HEURISTIC ranking

1. A universal improvement of the leading lower coefficient to $2(1+e^{\pi/\sqrt3})$ or more, 70%. A pair of high arms should have to undergo at least one relative reversal. If both arms can use the same late range parameter on an entire interval, charging the reversal can fail.
2. Superquadratic growth, 65%. A construction with a continuously changing alignment that unfolds the two arms at a bounded total cost would refute it.
3. C1, $\log(T/d)\le CP$, 50%. It remains to control the dependence on the logarithm of the bearing over **complex** angular neighborhoods. A necessary larger order would refute it.
4. C3, $T/d\ge cP^3$, 40%. A subcubic construction would disprove it. The estimates available for fixed budget in round 13 are very sensitive to a growing budget.
5. C2, $\log(T/d)=\Theta(P)$, 25%. A polynomial upper bound or superexponential lower bound would refute it.

**Most important missing lemma.** On the lower side, determine the cost of separating two material occurrences surrounding a trajectory of the initial interior. Next use the common range parameter from round 13 together with the orientation-independent inequality of round 11.
