# Round 29 · Reciprocal range clocks force a reversal

**PROVED by analysis, using the finite certificates of [round 27](27-lower.md).** For real $P=1/(1-v)$,
$$
 \boxed{\displaystyle\liminf_{v\uparrow1}\frac{T(v)}{dP^2}
 \ \ge\ C_{29}>52.69.}
$$
The explicit constant is (29.11) in [part C](29c-count.md). **NUMERICAL** $C_{29}\simeq52.6915771$. The speed threshold for any fixed loss is uncomputed. This is a coefficient improvement, with no upper bound of the same order proved.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$, also $\exp(CP)$ | PROVED with QUOTED input G1 in [round 21](21-lower.md), $C$ uncomputed |
| $v\uparrow1$ | $(C_{29}-o(1))P^2$ | $\exp(CP)$ | PROVED here and [round 26](26-upper.md) |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

## HEURISTIC selection and tests

1. If a pilot has sufficiently small corrected range, the two arms leave it on opposite sides, producing a gap of order $P^{1/2+o(1)}$ in physical units at a later fixed time in units of $P$, 75%. Straight motion gives the square root. An early turn that rotates both tangents onto the same side would defeat this without an energy cutoff. Success would give a polynomial lower floor for the gap.
2. Under a fixed quadratic budget these pairs must separate at a time determined exactly by the integral of the reciprocal range, 65%. The determinant of the reversed flow has the required exponent. A gap parallel to the front tangent, or a vanishing gradient in every inverse chart, would spoil the matching estimate. This would give an equality on a continuum of labels.
3. The separation times on the $P\log P$ clock fall into countably many groups, 65%. A continuously varying departure from equality would refute this. Analyticity in a parameter supplied by a common later observation suggests a countable zero set test. Combined with the first two statements it would make a range reversal compulsory.
4. A single reversal per group can be charged simultaneously with all later double crossings, 60%. The main danger is counting the same interval twice. If the charges can be isolated, the expected gain is a coefficient above 50.
5. Even allowing such reversals the clock cannot be constant on an open interval, 45%. An admissible analytic family with a compensating reversal would refute this. A proof would exclude the small-corrected-range case of quadratic growth.

The special factors are high-speed limits. Two or three labels do not supply an interval of paired launches. The straight first-run case already has a stronger asymptotic obstruction in [round 5](05-lower.md). Arbitrary waits, circular motion, speed changes and turns are allowed. All scalings use the same spatial and temporal units.

## PROVED · Complete argument

1. [Part A](29a-launch.md) uses a sharp pointwise inequality for the material tangent and the corrected range. A pilot with little early loss has two transverse arms. If no such pilot lasts long, the whole circle stays away from Harry longer. The radial exclusion is extended past time $P$ by pulling a proposed interval back to an intermediate time. The result is a dichotomy with a parameter $b\in[0,1]$.
2. [Part B](29b-split.md) parametrizes the arms by a later common ray with exponentially small error. Matching an exact scalar projection and integrating the determinant on a level graph give the upper bound on the reciprocal clock while the arms coincide in the limit. Forward Gronwall gives the opposite bound when they separate. The clock reads $1/2$ at the split. The analytic equality test groups the labels, and all pairs of launches in a group must reverse their range order.
3. [Part C](29c-count.md) charges the resulting expansion $F=e^{\pi/\sqrt3}$ and the two later hits using the same time axis. Earlier ranges are functions of later ranges with signed slopes in $[-1/F,1]$. Factoring through these maps even between actual hits separates the time charges. The resulting lower bound and (29.1) cross at (29.11).

**Lean checked subset.** [Split.lean](lean/Snitch/Split.lean) proves the angular barrier, the inverse-area algebra, the reciprocal-integral order test on a general measure space, the exponential constants and the last numerical optimization with the two limiting inequalities as hypotheses. [Occupation.lean](lean/Snitch/Occupation.lean) proves the directed-slope composition and the simultaneous occupation bound of part C for compact sets of double levels with disjoint time preimages. One can take compact subsets after discarding any exceptional null set, with arbitrarily small loss. The analytic compactness and growth arguments above are paper proofs.

## Hostile checks and abandoned shortcuts

* **REFUTED as an inference.** Equality of two limiting radii at one time alone gives no information about their finite-position gap exponent. Part A supplies a two-sided estimate and transversality, and part B uses an exactly equal projection of two nearby trial histories.
* **Abandoned.** Continuing the identity of initial norm 1 past scaled time 1 using the original closing bound. It gives no positive floor there. The intermediate common-bearing observation in part A is essential for this version of the argument.
* **Abandoned.** Adding the lengths of double level sets observed at different times without tracking their time preimages. Interpolating every graph independently would lose the required factorization. Part C first interpolates the scalar maps between observations, then composes them.
* All selected trajectories have positive physical range through every observation used for them. A zero in the $P$-scaled limiting motion is never used as an actual hit. The proof makes no differentiability assumption on the steering in time and chooses labels only after fixing the whole path.
* **Unresolved.** The ejection on opposite sides is proved for a specific energy regime. A tangency earlier in the motion can prevent the lower estimate (29.3) outside it. No superquadratic conclusion is claimed.

## HEURISTIC ranking after the proof

1. $T/(dP^2)\to\infty$, 80%. The analytic equality of reciprocal clocks is restrictive. A construction with a uniform quadratic deadline would refute this.
2. On every regular interval of labels of positive range, the integral in (29.5) cannot be constant, 55%. This could force $b=0$. A compensating set of order reversals from an admissible motion would refute it.
3. $\log(T/d)=o(P)$, 45%. A preparation fitting the uniform nonlinear theorem of [round 28](28-upper.md) at subexponential cost would get there. An exponential lower bound would rule it out.
4. C3, $T/d\ge cP^3$, 45%. The clock estimates need substantial uniformity for growing $K$. A subcubic upper bound would refute it.
5. C2, $\log(T/d)=\Theta(P)$, 35%. A matching exponential obstruction would settle the logarithmic order. A subexponential construction would refute it.

**Most important missing lemma.** Decide if a positive-time integral of the reciprocal radii pulled back from an aligned later ray can be constant on a regular interval. First the upper round will look for a preparation needing only the actual angular mass of the unresolved tips.
