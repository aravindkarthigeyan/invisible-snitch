# Round 18 · Reducing the leading logarithmic upper coefficient to two thirds

**PROVED by analysis.** With $P=1/(1-v),\ p=\lceil P\rceil,\ V=1-1/p$, the circle problem satisfies, for all sufficiently large $p$,
$$
 \boxed{\quad T(v)/d\ \le U_{18}:=\frac Vv
 \left(C p^{2/3}(\log p)^4\right)^p . \quad} \tag{18.1}
$$
Here $C$ and the threshold are absolute and not computed. In particular the limsup of $\log(T/d)/(P\log P)$ is at most $2/3$, down from 1 in [round 14](14-upper.md). C1, a polynomial bound and superquadratic growth all remain unresolved at this round.

| Range | Lower bound for $T/d$ | Upper bound for $T/d$ | Status |
|---|---|---|---|
| All $0<v<1$ | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED, some QUOTED inputs in [round 7](07-lower.md) and [round 2](02-upper.md) |
| $v\uparrow1$ | $(2B_1-o(1))P^2$ with $2B_1>15$ | $U_{18}$ | PROVED in [round 17](17-lower.md) and here |
| $0<v\le1/2$ | first row | also $140000/(2v)$, plus the slow bounds in [the baseline](00-baseline.md) | PROVED in [round 16](16-upper.md), QUOTED slow bounds |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED in [round 6](06-upper.md) |
| Fixed list size $N$ | $P$ and the conditional-on-spacing estimates in [round 13](13-lower.md) | $C(N)P$ | PROVED for finite lists |

## HEURISTIC selection and tests

1. Replace uniform smallness in the transformed graph by an integrated variation bound, 15%. The cancellation at a straight approach suggests this. A small-variation graph with a large integral after the transform would refute the particular method. A positive result might have led to C1.
2. Prove an all-order real sweep with an empty interval before the first actual label, 85%. The top derivative cancels, and the remaining source vanishes quadratically at constant data. An uncancelled linear difference divided by the gap twice would obstruct the proof. This would allow a logarithmic coordinate of the bearing without ever crossing its singularity at zero.
3. Produce two unequal extrema of angular drift by oscillating the position along a line in a slowly rotating frame, 75%. The second moment of the displacement can supply the second harmonic. Lack of control on the radial relaxation, or failure to get both the quadratic and simple zero, would defeat the construction.
4. Make the oscillatory error exponentially small in the inverse **slow** period, 55%. The linear radial rate is large but real. A loss of this rate in the averaging estimates would prevent lowering the leading logarithmic coefficient by this method. Together with the preceding two conjectures this targets the coefficient $2/3$.
5. Get C1 by using the same oscillation at fixed frequency, 10%. The normalized angular drift would then be of fixed size. A surviving periodic error amplified at order $p$ is an obstruction.

A straight heading fails to give the two types of angular zero, and uniform circular steering without the extra oscillation has no independent second moment in this argument. Two or three isolated directions would bypass all the required high derivatives. The hypotheses use only large $p$. For $v\downarrow0$ use the earlier slow-speed theorem instead. The motion is scaled by $d$ and retimed by $V/v$ exactly as in round 2.

## PROVED · Construction and proof

1. [Part A](18a-real.md) proves the real sweep for order $p$. It permits a comparison graph on a wide interval of analyticity and a much smaller residual on a narrower one. They receive independent smooth cutoffs in an empty interval. It also supplies the counterexample to test 1.
2. [Part B](18b-averaging.md) constructs the oscillating path and proves its analytic averaging estimate. In the logarithm of the scale the oscillation has amplitude and period of order $\epsilon$. One unit of the slow clock costs $\epsilon^{-2}$ in this logarithm. The period in the slow clock is of order $\epsilon^3$.
3. [Part C](18c-passage.md) specifies the prefix and parameters. An angular trajectory takes a time of order $m=(p\log^2p)^{1/3}/\log^2p$ to pass a quadratic zero, with a comparable variation in passage time over the input arc. Subsequent contraction at a simple zero converts this into variation of order $m$ in the **logarithm** of the angle. We continue the autonomous output in complex time, and separately control the actual error on narrow discs. The preparation costs $\exp(O(p))$.
4. [Part D](18d-landing.md) retains the virtual direction instead of shifting to the limiting endpoint. The real labels then land on an interval separated from the new origin. The analytic width of the comparison graph is at least $c m/(p\log^2p)$, and the residual is smaller than $\exp(-c p(\log p)^{3/2})$ even on polynomially narrow discs. The real sweep applies to the sum. The time bound in that part proves (18.1).

All four parts form one proof. No finite sampling or limiting identification of approximate and exact contact is used.

## Hostile checks and failures

* **REFUTED** as a general norm estimate, integrated transverse variation alone controlling this sweep. Even the integral of the transformed data can grow like $(p/2)^p/p^2$ at variation 1. The original cancellation argument remains valid for the actual straight-run length in [round 13A](13a-cancellation.md).
* **Abandoned** for C1, keeping the oscillation at fixed frequency with just the present averaging estimates. Then (18.10) is unavailable. An exponentially small constant independent of $p$ cannot pay for polynomially narrow discs through derivative order $p$.
* A complex continuation through the physical oscillating ODE for all initial values on the wider tube was never assumed. Imaginary time would make its forcing very large. Only the autonomous comparison equation uses complex time.
* The construction needs a positive minimum real tangent and its holomorphic logarithm. Subtracting the angle of the nearest actual target would destroy that property. The final run need not catch any label. The exact sweep does the catching.
* All data used in the construction are functions of the original problem and chosen constants. There is one path for the whole continuum. [Part D](18d-landing.md) gives a choice of widths independent of unspecified estimates.

## HEURISTIC ranking after proof

1. $T/(dP^2)\to\infty$, 70%. One must separate a continuum of paired trajectories whose limiting bearings agree. A uniformly quadratic construction would disprove this.
2. A coefficient below $2/3$ in the logarithmic upper bound, 70%. A second change of angular variable that multiplies the logarithmic range, or cancellation of the periodic discrepancies, could accomplish it. A matching lower bound would refute it.
3. C1, $\log(T/d)\le CP$ near one, 55%. The logarithmic distortion used here can be made at a cost $\exp(O(p))$ over a growing range. A necessary diverging factor multiplying $P$ would refute it.
4. C3, $T/d\ge cP^3$, 40%. Even the strengthened reversal bound still has bounded pair factors. A subcubic construction would refute this.
5. C2, $\log(T/d)=\Theta(P)$, 25%. Polynomial growth or a larger necessary logarithmic scale would both disprove it.

**Most important missing lemma.** On the lower side, prove a quantitative obstruction to simultaneous separation of the two early material occurrences at a bounded quadratic budget. Next use the structure of the limiting late dynamics from round 15. On the upper side the new target is to increase the width in the log-bearing variable from $p^{1/3}$ up to logarithmic factors to order $p$.
