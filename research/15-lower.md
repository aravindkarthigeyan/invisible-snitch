# Round 15 · Counting a common range twice at a late time

**PROVED.** With $P=1/(1-v)$,
$$
 \boxed{\quad \liminf_{v\uparrow1}\frac{T(v)}{dP^2}
 \ \ge\ C_{15}:=2(1+e^{\pi/\sqrt3}).\quad} \tag{15.1}
$$
**NUMERICAL** evaluation gives $14.26741481247\ldots$, improving $C_{11}\simeq13.80206$. No threshold for any specified loss from this coefficient is computed. The proof needs neither a lower bound on the thickness of a fold nor exact collinearity. The late observation precedes the hits of the particular large-range labels used there. It can be after the first hit of other labels.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs in [round 7](07-lower.md) |
| $v\uparrow1$ | $(C_{15}-o(1))P^2$ | $(V/v)(Cp)^p$ | PROVED here and [round 14](14-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| $0<v\le1/2$ | first row | also $U_8$ and the smaller quoted bounds of [baseline](00-baseline.md) | PROVED and QUOTED |
| Equally spaced $N$ | [round 13](13-lower.md), including $10^{-4}P\min(\log N,\log P)$ | $C(N)P$ | PROVED for this list |

## HEURISTIC selection and tests

1. At sufficiently late fixed times in the $dP$ scaling the limiting separated labels have a common asymptotic bearing up to $o(1)$ (90%). The energy of each is finite. Slow unbounded rotation tests the word “common”. This could make radial rather than planar variation sufficient.
2. The limiting radii of fast departures have image of measure at least twice the length of the departure time interval (80%). They should dominate all earlier distances. A singular change of labels might invalidate a naive derivative argument. Success allows a count independent of folds.
3. Two late physical preimages of almost all those radii force a full charge $1+f_1(-1)$ per level (80%). Repeated tangencies and a discontinuous order of hits are possible pitfalls. This gives (15.1).
4. The two occurrences necessarily have **separated** limiting final radii within bounded time in the $dP$ scaling (5%). A persistent common limiting trajectory would refute it. A quantitative version at a growing time could lead to superquadratic growth.

The first and fourth point in opposite directions. The fourth fails on the limiting trajectories in the proof, conditional on a bounded-budget sequence existing. The first allows persistent joint rotation. Finite sets with two or three elements have no interval of departure times. The high-speed limit is essential, and the argument makes no slow-speed prediction. A straight first leg is covered but already has a stronger restricted bound. No assumption is placed on waiting, speed changes or circular motion.

## PROVED · A double crossing costs both directions

At speed $v$ write $F_v=f_v(-1)$ using the weight of [round 3](03-lower.md). At an observation time $t$ use only labels still alive. Suppose a measurable set $A$ of ranges occurs at least twice, meaning at **two distinct labels** for each value. Then
$$
 (1-v)(T_{\rm path}-t)\ge(1+F_v)|A| . \tag{15.2}
$$
Use the ranges at $t$ as a function of the subsequent first-hit times $\tau$. Different labels have different hit times by noncontraction up to the earlier hit. For $\tau_1<\tau_2$ the radial minorant of round 3 gives
$$
 \max\{R_2-R_1, F_v(R_1-R_2)\}\le (1-v)(\tau_2-\tau_1), \tag{15.3}
$$
where $R_i$ are the ranges at $t$. In Lean this is the two-sign form of [oriented_radial](lean/Snitch/Minorants.lean). Extend the scalar function by continuity to the closure of its time domain, linearly across the gaps and constantly outside to $[t,T_{\rm path}]$. The two one-sided slope inequalities persist, by addition across the subintervals between the endpoints being compared. The case of fewer than two labels is trivial.

Apart from a countable set, every level in $A$ has a crossing in each direction. In fact discard endpoint values, all local extremal values (each interior one is an extremum on some rational closed subinterval), and the values at a fixed countable dense set of times. At two remaining distinct preimages take disjoint small neighborhoods in increasing order. Each contains values above and below. Taking a low point in the first and a high one in the second witnesses an upward crossing, and the opposite choices witness a downward one. The witnessing times can be taken in the dense set.

Refine finite partitions by inserting successively all the dense times. On each partition add the positive range increments and $F_v$ times the negative increments in absolute value. This is at most the left side of (15.2) by (15.3). Each sum is the integral over levels of the corresponding weighted count of partition edges crossing the level. For each retained level all sufficiently fine partitions in this sequence have count at least $1+F_v$ by the witnesses. Fatou's inequality proves (15.2). The interpolation concerns only the real ranges at the observation time. It is not a prescription for the order of pursuit.

## PROVED · Limits and a scalar coordinate for the high labels

Take $d=1$ and an arbitrary sequence with $P\to\infty$ and successful paths of deadlines $\le KP^2$ for a fixed $K\ge1$. If the liminf in (15.1) is finite we can select such a sequence approaching it, approximating the infimum as needed. Fix $0<\alpha<\beta<1$ and use the conclusions of [round 9, parts A](09-lower.md) and [B](09b-limit.md) on $[\alpha,\beta]$. For clarity about this use, the adaptations to (9.2) are given in [round 11](11-lower.md). In (9.3) the remaining drop in physical range before $\beta P$ is still at most 1, the dyadic levels start at $h\to\infty$, and none of the estimates require a particular length of the fixed interval. In part B the common lower range on each positive limiting subarc is chosen after fixing that subarc, as before. For the diagonal use rational times in $(\alpha,\beta)$ together with $\beta$. These arguments therefore give the following after passage to a subsequence.

* Parametrize the two branches between a high label and the first-hit reference by normalized material arclength at $\beta P$. They have uniform Lipschitz constants in space in the $P$ scaling. The scaled positions on the two branches converge uniformly up to that time.
* On a measurable full-measure set $S\subset(\alpha,\beta)$ the two chosen material parameters $\xi_P^\pm(s)$ converge to continuity values $\xi^\pm(s)$ of nondecreasing functions. These are interior values after discarding a null set, since the derivative in (9.4) is nonzero. The limiting relative positions in units of $P$ on the two branches agree and equal $Z(t,s)$ for $s<t\le\beta$, and are zero for $t\le s$. They have positive range for every $s<t\le\beta$.
* With $Z_s=Z(\beta,s)$ the derivative in the label time satisfies $|\partial_s Z_s|\ge2$ on $S$ after removing a null set. The derivative can just be taken relative to $S$ here.

Extend the scaled Harry paths by constants after their deadlines if needed and pass to a further subsequence converging locally uniformly for all nonnegative scaled times. Write $u_0$ for the a.e. derivative of the limiting path. This path is 1-Lipschitz. Each $Z(t,s)$ continues uniquely for $t\ge\beta$ by
$$
 Z_t=E-u_0,\qquad E=Z/|Z|.
$$
Indeed its range is nondecreasing and starts strictly positive. For each fixed $M>\beta$, the two real labels for $s$ remain alive through $MP$ for all large indices. Their physical range at $\beta P$ is at least $|Z_s|P/2$ while the possible loss to $MP$ is at most $M-\beta$. Their scaled positions converge up to $M$ to the indicated continuation by continuous dependence, using the integrated equation in absolute positions. Thus the limiting range is bounded by $K$ for every $t$ by closing at the actual later hit. This argument works on all finite intervals with the same subsequence. It requires no uniform convergence in $s$ with $|Z_s|$ tending to zero.

Define $Q(s)=\lim_{t\to\infty}|Z(t,s)|$. Then
$$
 |Q(s_1)-Q(s_2)|\ge |Z_{s_1}-Z_{s_2}|>0\qquad(s_1\ne s_2). \tag{15.4}
$$
For the first inequality $\int_\beta^\infty|E-u_0|^2\le2K$ for each trajectory by integrating the range derivative. Hence the difference of the two bearings is square integrable. It is uniformly Lipschitz in time since the two range floors are positive and the speeds bounded. It tends to zero, since otherwise disjoint intervals of a fixed positive length contribute a fixed positive amount to the integral. The limiting distance consequently equals the absolute difference of limiting ranges. Distances are nondecreasing. For strict positivity, at the later of the two departure times the earlier trajectory already has positive range and the other is zero. Use noncontraction from just after this time and continuity. In particular no convergence of a single bearing in absolute coordinates was needed.

## PROVED · Size and coverage of the set of limiting ranges

For each $\epsilon>0$ there is a compact set $S_0\subset S$ of measure at least $\beta-\alpha-\epsilon$ on which $Q$ is continuous. In fact it is measurable as the pointwise limit of the finite-time ranges, which are continuous on $S$ in the relative topology by the continuity of the chosen parameters and the positive-range flow. Use Lusin's theorem. The inverse on the compact image $Q(S_0)$ is continuous by injectivity. We have
$$
 |Q(S_0)|\ge 2|S_0|. \tag{15.5}
$$
To see this, fix $0<\eta<1$. On $S_0$ take the increasing sequence of subsets on which
$|Z_x-Z_s|\ge(2-\eta)|x-s|$ for every $x\in S_0$ with $|x-s|<1/n$. These subsets are compact by the strict inequality in the distance cutoff, and exhaust $S_0$ by differentiability. On each one split into finitely many pieces in intervals of length less than $1/n$, disjoint except for endpoints. On each piece the inverse of $Q$ is $1/(2-\eta)$-Lipschitz by (15.4). A Lipschitz real map multiplies outer measure by at most its Lipschitz constant, by interval coverings. The image pieces are disjoint up to endpoints by injectivity. Add, let $n$ increase and then $\eta$ decrease to zero. This proves (15.5).

Except for countably many points, a value $q\in Q(S_0)$ is approached by points of $Q(S_0)$ on both sides, since the open complement of a compact subset of the line has countably many component intervals. Take a compact subset $A$ of these values of measure at least $|Q(S_0)|-\epsilon$. At each $q$ choose $s_1,s_2\in S_0$ with $Q(s_1)<q<Q(s_2)$ and both arbitrarily close to $s=Q^{-1}(q)$ by continuity of the inverse. The order of $s_1,s_2$ is irrelevant. On each of the two material branches at time $\beta$ the entire interval of parameters between the chosen ones can be kept in a small interior neighborhood with a positive limiting range floor, by continuity there. The two branches' neighborhoods are disjoint on the original circle for the approximants, since the respective parameters are strictly interior. Uniform convergence at $\beta$ and convergence of the endpoints give the same floor with a factor $1/2$ on both intervening intervals for all large indices.

Take a small open interval around $q$ whose closure lies strictly between the two selected limiting ranges. Finitely many such intervals cover $A$. Now take **one** fixed $M>\beta$ large enough that each selected pair of limiting ranges at $M$ still strictly brackets the closure of its chosen interval. For all large indices the same holds for the two actual endpoint pairs in units of $P$ at time $MP$ by convergence. All labels in the intervening material intervals are still alive by their uniform floor at $\beta$ and closing. Continuity along those intervals gives each level of $PA$ at least two distinct preimages in the actual front at $MP$.

Apply (15.2) there. Divide by $P$, take the liminf, and use $F_v\to F_1=e^{\pi/\sqrt3}$ from round 3. This gives
$$
 \liminf T_{\rm path}/P^2
 \ \ge\ (1+F_1)|A|\ \ge\
 (1+F_1)\big(2(\beta-\alpha)-3\epsilon\big).
$$
Choose the starting sequence to approach the original liminf and then let $\epsilon,\alpha\downarrow0$ and $\beta\uparrow1$. Similarity restores $d$. This proves (15.1).

## Referee checks and failures

* The order of limits is essential. The time $M$ is fixed after the compact set and brackets are chosen, before returning to the prelimit paths. No path of duration $KP^2$ is run for infinite time. Loss of a positive fraction of $P$ in range during an uncontrolled growing observation time would break the argument.
* The two occurrences may be arbitrarily close. Each is nevertheless realized by a different initial label before its hit. The scalar crossing count only uses their distinct times. Counting geometric points **after** taking the limit could lose one occurrence.
* **Abandoned.** Forcing a reversal between particular adjacent pairs of material labels. The order of hits can have jumps. Range crossings in chronological order already include all the needed changes of direction without that assumption.
* One cannot use two or three labels in place of the measurable family, nor deduce a uniform rate of convergence of $T/(dP^2)$ from this compactness argument. It still leaves open whether that quotient is bounded.

## HEURISTIC ranking and next step

1. Superquadratic growth, 70%. Common rays at infinity cost both orientations already. To go further one must exploit the time or spatial profile of the separation of the actual labels. A quadratic family would refute it.
2. C1, $\log(T/d)\le CP$, 50%. A continuously adjustable angular preparation might remove the factor $p$ in (14.1). A larger necessary logarithmic order would disprove it.
3. A stronger coefficient through splitting at several quiet times, 50%. If the common change of direction required to separate the arms first reverses both at once, the orientation cost could be incurred more than once. A strategy with only a single final reversal would challenge this.
4. C3, a cubic lower bound, 40%. Uniformity with respect to $K$ remains a serious issue. A subcubic construction refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 25%. It fails for polynomial growth and for a larger necessary logarithmic order.

**Most important missing lemma.** Find a quantitative obstruction to keeping the two occurrences of a continuum of limiting radii together, then unfolding them within the available range budget. The next round returns to the upper bound and tests whether the final power substitution can be avoided.
