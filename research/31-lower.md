# Round 31 · A lower bound from two reversals

**PROVED in the analytical draft**, conditional on the preceding written arguments and the indicated arithmetic certificates. Let $d>0$ and $P=1/(1-v)$. The claim is

$$
\liminf_{v\uparrow1}\frac{T(v)}{dP^2}
\ge \frac{379919}{22075}\exp\left(\frac{2\pi}{3\sqrt3}\right)>57.66.
$$

**NUMERICAL.** The right side before rounding is approximately $57.6685464$. The result supplies no explicit speed threshold. It improves the coefficient in [Round 29](29-lower.md), leaving the power unchanged.

## How the proof fits together

1. [Round 29A](29a-launch.md) separates a costly initial delay from a family of pairs of trajectories. [Round 29B](29b-split.md) finds groups that split at a common time and have the same integral of reciprocal range.
2. [Part A](31a-continuation.md) extends this integral as a real analytic function along an interval of a ray. At its left endpoint the limiting initial range vanishes. Comparing that endpoint to interior points forces two changes of radial order. Auxiliary trajectories enter through limits from inside the interval. No target is continued through capture.
3. [Part B](31b-count.md) accounts for the resulting delay on the same time axis as the repeated crossings of [Round 25](25-lower.md). It retains the original time in the two-point inequality. Dropping this correction would incorrectly increase the bound.
4. The case with no positive group uses [Round 29C](29c-count.md). The final inequality applies along any sequence of successful paths with bounded normalized deadlines, including paths approaching the infimum.

## Verification boundary

The [Round 27](27-lower.md) comparison and the [new arithmetic](certificates/price31.py) feed the count. [Delayed.lean](lean/Snitch/Delayed.lean) verifies the shifted count under explicit hypotheses on the ordered records, and derives the rounded inequality from the limiting inequalities. It does not derive those hypotheses from the pursuit ODE. The analytic continuation, simultaneous subsequence choices, and endpoint comparisons in part A are priorities for independent review.

**Open.** The additional endpoint condition at the end of part A rules out certain descriptions with only finitely many jumps. Continuous variation and infinitely many jumps near the endpoint remain possible. This argument gives neither a superquadratic lower bound nor a quadratic upper bound.
