# Round 31A · Continuing a common reciprocal clock to a zero of its starting range

**PROVED.** The setup is the bounded quadratic sequence of [round 29](29-lower.md). Space is divided by $P=1/(1-v)$, physical time is used in subscripts, $d=1$, and the limiting deadline in units of $P^2$ is denoted by $D$. Use
$$
 F=e^{\pi/\sqrt3},\qquad G=11.9,\qquad E=e^{2\pi/(3\sqrt3)}.
$$
As before all subsequences and constants controlling the charts can depend on the initial choice of losses. We prove an additional constraint on the whole selected front triggered by any positive-measure group from (29.5).

## The aligned reversal inequality with one unit of charge

Use [round 19](19-lower.md), (19.2), with $c=1$. The proof by differentiation there is a statement that $D_{12}g(q)+r_1+(1-v)t$ is nondecreasing for an ordered pair of positive-range trajectories, where $D_{12}$ denotes distance, $q=(r_2-r_1)/D_{12}$. It holds on every interval where both exist, independently of any later contacts. The calculation uses $c>0$ and is valid at 1. The exact piecewise linear choice in [price31.py](certificates/price31.py), using the verifier in [dual19.py](certificates/dual19.py), passes (19.2) for all 16,384 intervals with
$$
 g(-1)=374782705275/34359738368>10.9,\qquad g(1)=1 .
$$
These numerator and denominator bounds use integer arithmetic and $v\ge99999/100000$.

Take two aligned observations $o(P^2)$ apart, meaning that within each observation the pair's directions differ by $o(1)$. If label 1 initially has the larger limiting radius $r_1>r_2$ and label 2 finally has the larger limiting radius $s_2>s_1$, then
$$
 s_2\ge r_1+(G-1)(r_1-r_2),\qquad
 s_2-s_1\ge F(r_1-r_2). \tag{31.1}
$$
Indeed in the first comparison take limits of the monotone quantity just described, with $q$ going from $-1$ to $1$. The time term after scaling tends to zero. The second is [round 3](03-lower.md). Only strictly separated limiting values are needed for (31.1). We will apply this also to auxiliary histories with no prescribed hit.

## Choosing the late observation and its ray

Use $b,B=b+E(1-b)$ from [29A](29a-launch.md), and suppose $b>0$. Choose $0<\alpha<b_0<b$ and $b_0<\beta<B$. In addition to the selections of [29B](29b-split.md) retain the generic brackets of round 15 over the **whole** interval $(\alpha,\beta)$, losing at most a prescribed $\eta>0$ of launch times. The same finite-collection procedure applies, with all its positive floors. Use the aligned observation $t_{\rm obs}$ and obtain a compact set of ranges there of measure
$$
 L\ge 2(\beta-\alpha)-3\eta
$$
attained at two distinct limiting hit times except on a null set, by round 25A. Keep the special selections on $(\alpha,b_0)$. Write $Q(s)$ for their limiting range at $t_{\rm obs}$.

There are positive-measure groups of common split time containing a positive-measure set of launches with $Q(s)>q_*$ for any fixed
$$
 0<q_*<2(b_0-\alpha-\eta).
$$
Here we require at least one such group for each fixed $q_*$. Otherwise almost all retained special times have $Q(s)\le q_*$ by countability. Taking compact subsets of nearly full measure and applying (15.5) contradicts this inequality. Choose such a group, of time $\tau>0$. Use the notation $t_\sigma=P(\beta+\sigma\log P)$ and $Y(s)$ from part 29B.

Choose a sequence of good $\sigma_j\uparrow\tau$ and observation times $t_*=t_{\sigma_{j(P)}}$ with $j(P)$ increasing sufficiently slowly to infinity. At these times all the selected material intervals have asymptotically common bearings, and the radii of the chosen special labels converge to $Y(s)$ at every retained $s$ of this group. Here is one justification of the simultaneous limit. On the finite collection of real trial intervals, for each fixed $j$ the approximating maps converge uniformly on the limiting intervals, also allowing an $o(1)$ displacement of the parameters by reverse contraction. The limiting radii are 1-Lipschitz in the trial arguments and nondecreasing in the observation times, hence converge uniformly to their left limits on the compact argument intervals, by a finite net. Use a diagonal sequence and the convergence of the individual arguments. At each such time one real ray through Harry, with unit direction $w_P$ chosen from one selected label, therefore contains points within scaled distance $o(1)$ of **all** the selected trajectories.

## Defining the starting ranges of the virtual histories

Use the whole ray, with real parameter $y\ge0$, at $t_*$. For $0<\sigma<\tau$ integrate the point $y w_P$ backward to $t_\sigma$ when this precedes $t_*$. Let $c_{P,\sigma}(y)$ be the minimum of its scaled range on this interval, assigning 0 if it reaches zero in reverse or starts there. All times here are finite. The solution extends to a first zero or throughout by bounded speed and local uniqueness away from zero. We only take limits for fixed $\sigma$ and may ignore finitely many indices with $t_\sigma\ge t_*$. Then
$$
 0\le c_{P,\sigma}(y)\le y,\qquad
 |c_{P,\sigma}(y)-c_{P,\sigma}(z)|\le |y-z|.
$$
Indeed reverse distances do not increase until the first zero. If one reaches zero, at that time the other's range is at most the terminal distance, which also bounds the difference of minima. The functions increase with $\sigma$. Whenever the minimum is positive, the range at $t_\sigma$ exceeds it by at most $O(\log P/P)$ by closing over the observation window.

After a diagonal subsequence over a countable dense set of $\sigma$ and bounded $y$ intervals we have locally uniform limits $c_\sigma(y)$ for all $\sigma$ in a full-measure set. More explicitly take monotone limits in $\sigma$ first on rational $y$, discard their countably many discontinuities, and use the Lipschitz estimate and finite nets. Set
$$
 C(y)=\lim_{\sigma\downarrow0} c_\sigma(y).
$$
This is a nonnegative 1-Lipschitz function, bounded by $y$. **The lower end of this clock is an interior limit.** A change in range before all positive logarithmic times need not be reflected in the radius at $t_{\rm obs}$.

For every record obtained by taking limits of actual selected trajectories with radius $x$ at $t_{\rm obs}$ and $y$ at $t_*$ we have
$$
 C(y)\ge x>0 .
$$
In fact actual trajectories have a common positive floor after $t_{\rm obs}$ by closing. Their endpoints approach $yw_P$, so the virtual histories track them with $o(1)$ error on every such interval by nonexpansion. The assertion follows by closing and then taking the two limits. The same tracking implies for each selected $s$ that the limits $c_\sigma(Y(s))$ are its good-time limiting radii a.e. In particular
$$
 \int_0^\tau\frac{d\sigma}{c_\sigma(Y(s))}=\tfrac12 . \tag{31.2}
$$

## Regularity and simultaneous alignment on the virtual domains

On every compact subinterval of $\{C>0\}$, all $c_\sigma$ at the retained times have a common analytic width and bound. For a fixed $\sigma$ the prelimit trajectories all have range at least half the positive minimum of $C$ on that subinterval for sufficiently large indices. They are also bounded by their terminal radii plus $o(1)$ by closing. Reverse complex contraction of [round 5](05-lower.md) and the analytic square root on smaller disks now give uniform holomorphic estimates depending only on the interval and the lower floor, **independent of $\sigma$**. The prelimit minimum itself need not be analytic. Use instead the endpoint ranges at $t_\sigma$, differing by $o(1)$ as noted above. Subsequence compactness and the real limit prove the assertion for $c_\sigma$.

After one more subsequence, at almost every $\sigma$ all fixed points of $\{C>0\}$ have asymptotically equal bearings at $t_\sigma$ on the histories just used. Indeed take countably many dense arguments and compact time intervals inside $(0,\tau)$. To ensure existence use a slightly earlier retained time for each interval. For each point the integral of $|u-e|^2$ in $d\sigma$ is $O(1/\log P)$ by the accounting identity between positive ranges in units of $P$ bounded above and a time interval of order $P\log P$. Take an almost-everywhere subsequence and extend to all arguments by the uniform range floors on compact sets and reverse contraction. Consequently any pair from this open set satisfies noncontraction and both inequalities of (31.1) at any two retained good times of strict reversal, including $t_*$ as the final observation. The same comparisons hold with $C$ at the initial end when the inequalities of order there are strict, by taking good times down to zero.

On each connected component $J$ of $\{C>0\}$,
$$
 A(y)=\int_0^\tau\frac{d\sigma}{c_\sigma(y)}
$$
is real analytic. On small real neighborhoods compactly inside $J$ all reciprocals have convergent Taylor series on a common disk with uniform bounds by the preceding estimates. Integrate the series on smaller disks, using measurability of the real derivatives from difference quotients. No limiting rate in $\sigma$ is required. The integral formula is unaffected by deletion of null sets of times.

## Two reversals forced by the left endpoint

All selected $Y(s)$ above lie in a bounded interval with $C(Y(s))\ge q_*>0$. They are distinct for distinct $s$ by (29.9). Choose one, $Y(s_*)$, which is a nonisolated point of this set. Write $q=Q(s_*)>q_*$ and let $J=(a,d_*)$ contain $Y(s_*)$, allowing $d_*=\infty$. By (31.2) and the identity theorem,
$$
 A(y)=1/2\quad\text{on }J,\qquad a\ge2\tau>0,\qquad C(a)=0 .
$$
The middle bound follows from $c_\sigma(y)\le y$. If $d_*$ is finite then $C(d_*)=0$ as well. The function $c_\sigma(a)$ is defined by the Lipschitz limit, possibly zero. Fatou from the interior gives
$$
 \int_0^\tau\frac{d\sigma}{c_\sigma(a)}\le1/2 ,
$$
interpreting a zero denominator as $+\infty$. This does not assume a single history at $a$ exists at every time.

For any $y\in J$ the initial ordering is $C(y)>C(a)=0$. There is a good time with $c_\sigma(a)>c_\sigma(y)$. Otherwise the integral at $a$ would be strictly greater than that at $y$, since the original strict order holds throughout a short initial interval of good times. Take actual ray arguments $a'<y$ inside $J$ tending to $a$. For large enough indices in this **argument** sequence the same two strict orders hold at the initial end and the chosen good time. The terminal ordering at $t_*$ is $a'<y$ again. Thus (31.1) over the first reversal gives
$$
 a\ \ge\ G C(y).
$$
Indeed $a'\ge c_\sigma(a')\ge C(y)+(G-1)(C(y)-C(a'))$. Using the distance comparison for both reversals and passing to $a$ gives
$$
 y-a\ \ge\ F^2 C(y). \tag{31.3}
$$
If $d_*<\infty$, compare with $d'<d_*$ tending up to $d_*$. The initial ordering $C(y)>C(d')$ reverses by $t_*$. Hence
$$
 d_*-y\ge F C(y),\qquad d_*-a\ge(F^2+F)q, \tag{31.4}
$$
using $y=Y(s_*)$ in the second inequality. No actual target was asserted to begin or end at either boundary.

For a selected record with terminal range $y\le a$, compare to interior arguments decreasing to $a$ in (31.1). Since $C(y)>0$ the case $y=a$ is impossible. These comparisons give $a\ge G C(y)$ there too. Likewise for $y>d_*$, if the upper endpoint is finite, noncontraction against arguments tending to $d_*$ gives $y-d_*\ge C(y)$. Combining the results, for **every** selected record with range $x$ at $t_{\rm obs}$ and hit time $\lambda=(t_{\rm hit}-t_{\rm obs})/P^2$ in the limit,
$$
 \boxed{\quad x>a/G\quad\Longrightarrow\quad
      d_*<\infty,\qquad \lambda\ge y\ge d_*+x.\quad} \tag{31.5}
$$
We used closing from $t_*$ to the actual hit and $(t_*-t_{\rm obs})/P^2\to0$. In all cases $D\ge Y(s_*)\ge a+F^2q$. These estimates are applied in [part B](31b-count.md).

## Further necessary condition on a whole interval

**PROVED.** At each good time the value $c_\sigma(a)$ is either strictly below **every** $c_\sigma(y)$ for $y\in J$ or strictly above every such value. Indeed
$$
 |c_\sigma(y)-c_\sigma(a)|\ge C(y)>0
$$
by noncontraction applied to interior approximations to $a$ and continuity. Use connectedness in $y$. In particular the two reversals just found can be taken at common times for every $y$ in the whole interval. At all sufficiently small good times the endpoint is below, by testing one interior $y$ and using $C(a)=0$. At some later good time it is above, by the reciprocal clock comparison for one interior $y$. It is below in the terminal ray ordering.

Also $A(a)=1/2$. In the initial time portion all integrands in the interior are bounded above by the integrable $1/c_\sigma(a)$. For times $\sigma$ bounded away from zero, $c_\sigma(y)\ge2\sigma$ by the monotone integrand and the value $A(y)=1/2$, also valid at $a$ by continuity. Dominated convergence gives the assertion. In particular $c_\sigma(a)>0$ for every good $\sigma>0$. If on a fixed initial interval of good times the radii are independent of time on even a single open subinterval of $J$, analyticity gives the same assertion throughout $J$. Continuity would then give $c_\sigma(a)=C(a)=0$ there, impossible. This excludes a description using only finitely many jumps between constant aligned states. It does not exclude continuous variation or infinitely many jumps accumulating at the lower time endpoint.
