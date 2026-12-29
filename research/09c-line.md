# Round 9 · The two intervals on the purported line

**PROVED, continued from [part B](09b-limit.md).** Retain the assumption of deadlines $\le KP^2$ and take $\gamma=1/10$. Write $\sigma=10^{-8}$.

Choose a typical $s\in(a,b)$ as in parts A and B with both limiting ranges $r(b,s)>4\sigma$. Such points have positive measure by (9.3), since $2\cdot10^6(5\sigma)< b-a$. Require also continuity and differentiability of both $\xi$ there and $|\partial_s Z(b,s)|\ge2$ on both sides. We can and do arrange the following stronger quiet condition for almost every such $s$ along a further subsequence:
$$
 \sup_{0<\ell\le\delta P}\frac1{\ell}\int_{Ps}^{Ps+\ell}|u(y)-u_0(s)|\,dy\le .01
 \tag{9.7}
$$
for some fixed $\delta=\delta(s)>0$ with $s+\delta<b$, for all sufficiently large indices. Indeed the one-sided maximal function of $|u(P\cdot)-u_0|$ on $[a,b]$ tends to zero in measure by the interval covering estimate and strong convergence. Extract a subsequence converging a.e., and use the right Lebesgue point property of $u_0$. We choose $s$ on this full-measure set as well.

Put $w=u_0(s)$. On both branches the labels selected at $s$ satisfy $-X(Ps+h)=2h w+o(h)$ in physical units. In fact (9.2) holds and $w_s\to w$ by the maximal estimate, differentiation on intervals of length $h/P$ and the quiet window in part A. We claim for $h\le\ell\le\delta P$,
$$
 \rho(Ps+\ell)\ge1.8\ell .
$$
Write $V(\ell)=-X(Ps+\ell)$ and compare with $2\ell w$. While the asserted lower bound holds, the normalization identity gives
$$
 |V/|V|-w|\le |V-2\ell w|/\sqrt{2\ell|V|}\le .6|V-2\ell w|/\ell .
$$
In the integral equation $V'=vV/|V|+u$, (9.7), the initial error and the speed difference cost together at most $.02\ell$ for large indices. Thus up to any first failure the supremum $M$ of $|V-2\ell w|/\ell$ satisfies $M\le .02+.6M$. This prevents a first failure by continuity.

For these two labels the initial distance at $Ps+h$ is at most $5h$. The chord estimate in part B, with an extra factor $v\le1$ on the right, shows
$$
 D(Ps+\delta P)\le 5h(\delta P/h)^{1/1.8}.
$$
Up to $bP$ both ranges stay above $\delta P$ by closing for large indices. We obtain
$$
 D(bP)\le 5e^{1/\delta}P^{.6} . \tag{9.8}
$$
The power is $1/10+(9/10)/1.8=.6$. No quantitative rate of convergence of Harry's velocity was used. In this proof constants such as $\delta$ can depend on the chosen subsequence and time but the power does not.

Suppose now the survivors lie on one line at some physical time $U\le10^{-12}P\log P$ on each path of the sequence. Necessarily $U>bP$ by winding before the first hit. At $bP$ each of the two chosen labels has range at least $3\sigma P$. A whole fixed material neighborhood of each chosen parameter has range at least $2\sigma P$, by the uniform Lipschitz estimate. By closing every such label survives through $U$ with range at least $\sigma P$, since $10^{-12}\log P=o(P)$. Thus (9.8) implies
$$
 D(U)\le 5e^{1/\delta} P^{.6+10^{-12}/\sigma}=o(P).
$$

On each arc choose nearby continuity points $s_-<s<s_+$ of the limiting index map for which the positions at $b$ differ from the central one by a fixed positive amount in scaled units. This is possible on both sides by the nonzero derivative at $s$. Take them close enough that the whole intervening material interval lies in the positive-range neighborhood just used. The two branch neighborhoods can be chosen disjoint in the original circle. The limiting material parameters are interior on both sides, since $\xi$ is nondecreasing and $Z(b,\cdot)$ has nonzero derivative there. The strict interior positions and endpoint separations pass to the approximants by convergence. In physical units the endpoint distances to the middle label on each branch are at least $cP$ at $bP$ for some fixed $c>0$ (not computed). They cannot decrease.

At $U$ each of these two disjoint material intervals maps continuously and injectively into the line, by survival and noncontraction. Its image contains the interval of radius $cP$ on both sides of the middle label by monotonicity on a line. The two middle labels are $o(P)$ apart, forcing overlap. This contradicts noncontraction between the two branches. This contradiction for every putative sequence proves (9.1) and the stated refutation of C5.

## Hostile checks

* The proof uses only absolute continuity with the speed limit. Its selection of labels may depend on the entire path. No feedback strategy is assumed. All pre-limit comparisons are strictly before the respective first contacts. The macroscopic zeros in the limit are not declared to be real captures.
* It would be invalid to pass a length lower bound through uniform convergence alone. In (9.4) the analytic comparison has error smaller than the packing separation and converges with its derivatives. The ordered partitions give the required direction of the limiting length inequality even when the comparison parameter reverses.
* The conclusion uses the two sides as **different occurrences**. Identical macroscopic positions in (9.6) alone would also be compatible with a hairpin of vanishing thickness. To deduce a finite-time obstruction we used the quantitative estimate (9.8) and exact one-dimensionality at $U$.
* A proposed shortcut from closeness to a line to overlap is **REFUTED** by two disjoint parallel segments at arbitrarily small positive distance. This is a geometric counterexample to the shortcut, with no assertion of reachability.
* **PROVED refinement.** For every $\zeta>0$ the exponent $.6$ in (9.8) can be replaced by $1/2+\zeta$, on almost every departure time after selection of a subsequence and thresholds depending on $\zeta$. In part A choose $\gamma>0$ sufficiently small, and in (9.7) replace $.01$ by a sufficiently small constant to give a range lower bound $(2-\beta)\ell$ with $\beta$ arbitrarily small by the same bootstrap. Choose $\gamma,\beta$ so that $\gamma+(1-\gamma)/(2-\beta)<1/2+\zeta$. This is an upper bound on the gap, with no lower bound on its thickness.

## HEURISTIC ranking

1. $T/(dP^2)\to\infty$ for arbitrary paths, 70%. A quadratic strategy would need to separate the two nearly coinciding sheets with extraordinary accuracy throughout an interval of departure times. A strategy that does this without exact collinearity refutes the conjecture.
2. C1, $\log(T/d)\le CP$ near one, 50%. A preparation that removes the narrow analytic layer before landing could achieve this. A universal superexponential lower bound would refute it.
3. C3, $T/d\ge cP^3$, 40%. This would require a quantitative strengthening that works with $K$ growing, or a different argument. A subcubic upper bound refutes it.
4. C2, $\log(T/d)=\Theta(P)$, 25%. A polynomial upper bound or superexponential lower bound refutes it. No classification follows from (9.1).
5. A polynomial construction by successive analytic approximations and corrective maneuvers, 20%. It must accommodate both sheets before the final sweep. A superpolynomial lower bound refutes it.

**Most important missing lemma.** Exclude unfolding two sheets of initially sublinear separation into distinct radius intervals during an arbitrarily long near-alignment, even when the same steering history can include further turns. The next upper round seeks an alternative to the singular power substitution in the final landing.
