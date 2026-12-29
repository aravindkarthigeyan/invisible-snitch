# Round 26 · An exponential deadline for the entire circle

**PROVED by analysis. C1 holds.** There is an absolute constant $C$ such that for all $0<v<1$,
$$
 \boxed{\qquad T(v)\le d\exp\!\left(\frac{C}{1-v}\right).\qquad} \tag{26.1}
$$
The constant is **not computed**. There is no claim of an exponential lower bound or of optimal growth. In particular the distinction between polynomial and superpolynomial growth remains open. The construction improves $\log(T/d)\le P\log\log P+O(P)$ to $O(P)$ where $P=1/(1-v)$. The earlier [explicit deadline](02-upper.md) is still useful when numerical constants are required.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$, also (26.1) | PROVED with QUOTED input G1 in [round 21](21-lower.md) |
| $v\uparrow1$ | $\liminf (1-v)^2 T/d>16.274$ | $\exp(C/(1-v))$ | PROVED [round 25](25-lower.md) and here |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

The proof uses the preparation through [round 22](22-upper.md). The new steps are self-contained in parts A–E below, apart from the previously proved preparation, averaging identities and elementary real cutoff. This is a mathematical construction of one path, with no oracle reporting where an actual target is.

## HEURISTIC selection and tests at the start of the round

1. A nearly straight run with very small transverse inputs can send a near-ray graph onto any fixed small analytic profile to exponential accuracy, 80%. The linearized coordinates suggest polynomial approximation. Intermediate blowup before the last clock time would refute the construction. This would give a new steering tool.
2. Take a reversal followed by a unit-speed path of slope proportional to $s^{-1/2+1/\log p}$ in the new longitudinal coordinate. Its inverse contact curve should have a parabolic coordinate varying linearly to first order with the logarithm of the intended hit range divided by $\log p$, 70%. Loss of complex continuation at small times tests this. A fixed-width chart in that logarithmic coordinate would let the steering tool work on a polynomial ratio of distances.
3. An exponentially small graph error is correctable around that gently turning reference over the full interval, 45%. Crude estimates give an exponential coefficient in the linearized equation. If that were intrinsic, even the prepared error could be too large. A tame estimate would give C1.
4. A single straight shift of the prepared graph toward Harry suffices to create the same ratio at cost $\exp(O(p))$, 10%. Shrinking an initial positive gap by a factor $p^c$ on a straight run makes the transverse amplification $p^{c(p-1)}$. This is the wrong scale for that strategy.

The construction uses a nondegenerate interval correction. Two or three labels alone would not test it. The equations allow the appropriate retiming for $v$ close to one, and use the previously proved small-speed construction away from one. The proof uses the actual trajectories at each turn, including all changes of frame.

## PROVED · The path and proof

Normalize $d=1$, set $p=\lceil1/(1-v)\rceil$ and $V=1-1/p$. First work for target speed $V$, for sufficiently large $p$. Here are the steps in their physical order. The proofs of all new estimates are in the linked parts.

1. **Prepare a near-ray graph.** Choose a fixed sufficiently large integer $J$, $n=Jp$. Follow the prefix in [part E, step 1](26e-joining.md), which is [round 22](22-upper.md) up to its final graph with the last retreat factor changed to $F=e^{200n}$. This uses the exact first-contact run and the wait and return of [round 2](02-upper.md), the two angular changes of [round 12](12-upper.md) with the first two rows of [its table](12b-scales.md), the change in [round 22A](22a-change.md) and the repeated [spirals](20a-spiral.md), [retreat and virtual approach](20b-iteration.md). The actual graph has height at most $e^{-190n}$ on a tube of width $c/\log p$. The previous sweep on this graph would have incurred the extra $\log\log p$ in the exponent.
2. **Wait and steer.** After the wait and normalization by $R'$ of part E, the relative vectors in the old axes have the form $q(1-w_{\rm par}^2,2w_{\rm par})$ with $q$ close to 1. Use [part A](26a-control.md) to choose $n$ consecutive unit-duration pulses in target-speed units, a straight continuation to time $100n$ and another straight duration $\sqrt p$. The input function is specified by [part E, step 2](26e-joining.md), using the inverse hit curve in [part B](26b-reference.md). Exponential smallness of the pulses allows Harry's actual speed to stay at most 1.
3. **Reverse and follow a gently turning path.** Reflect the first coordinate, with no displacement, and put Harry's starting longitudinal coordinate at $s=1$. In units of $R'$ for distance and time use the unit-speed curve of [part B](26b-reference.md) until $s=p a_0$, $a_0=p^{.249}$. Its reference points would be caught at $s=p\lambda$ with $\lambda$ between $p^{.2499}$ and $p^{.2501}$. The actual data at the switch differ from the reference by an exponentially small height on disks of radius comparable to the local distance. [Part E, steps 3–4](26e-joining.md) proves this for the entire curve, then gives a real extension of the error in the unoccupied intervals.
4. **Correct the remaining error and catch the graph exactly.** Use [part C](26c-stability.md) and [part D](26d-nonlinear.md) for the characteristic iteration initialized on the actual extended graph. The input condition (26.10) follows from (26.21) with a fixed $J$ large enough, since the exponential constant in (26.21) is independent of $J$. The correction uses a contour summation of the terms linear in the graph error. The nonlinear remainder is quadratic. All targets still alive at the start of this step have exact hits by $a=2p^{.251}$. Earlier contacts remain valid, and at no stage is the law evaluated at zero range.

To summarize the estimates, the width $1/\log p$ becomes sufficient because the reference family has
$$
 q=\frac{(\sqrt{w^2+y^2}-w)}2
     = \exp\!\left(2\left(\frac{\log\lambda}{\log p}-\tfrac14\right)\right)+o(1).
$$
This formula has a holomorphic error on a fixed disk in $\log\lambda/\log p$. The inverse turns the available width into disks of radius proportional to $\lambda$. The sweep then differentiates a weighted error containing $(x-a_0)^{p-1}$. This cancels all but one or two inverse powers of local disk radius, as shown explicitly in (26.21). No uniform-width meromorphic parametrization of the original straight front, excluded in [round 24](24-upper.md), was assumed.

The path cost before the new normalization and the unit $R'$ are $\exp(O_J(p))$. Once normalized, the wait, pulse stage and continuation take at most $(1+100n+\sqrt p)/V$. The reference segment takes at most $2pa_0$ by $|h(s)|<1$ for $s\ge1$. The perturbed sweep takes at most $4p^{1.251}$. Thus the entire time is at most $\exp(C' p)$ for an absolute $C'$ with $J$ fixed. Multiplying duration by $V/v$ and distance and duration by $d$ gives an admissible path at speed parameter $v$, since $V\ge v$ and $v(V/v)=V$. Near one, $V/v$ is bounded and $p<P+1$ unless equality in the ceiling formula has already made $p=P$. This gives (26.1) near one after changing the constant. For $0<v\le1/2$ use the speed-$1/2$ bound for $v$ bounded away from zero, and the quoted small-speed bound of [the baseline](00-baseline.md) near zero. On the remaining compact speed interval use $U_2$ with bounded $p$ and bounded $V/v$. Enlarging $C$ covers all these intervals.

### Specifying choices without a numerical threshold

The proof specifies a family indexed by a large fixed integer $J$ and a small fixed cutoff fraction $c_3$. Any constants satisfying the proved estimates suffice. A selection rule with no unknown constants as inputs is also possible. For each $p$, take $J\ge1$ and $c_3=2^{-k}$, $k\ge4$, by increasing $J+k$ and then increasing $J$. Test for the stated well-defined real charts through the final extension, with positive ranges before the sweep except for the exact initial hit. In the last iteration require all iterates to exist on (26.9), to be bounded with uniformly bounded Lipschitz constants for that $p$, with $|U|\le1/4$ and $|H(a,a)|\le1$, and to converge uniformly. These are predicates on explicit functions of the initial data. They do not use the actual target or its future hit time. The real reconstruction in part D then applies by the same characteristic formula and equations. For sufficiently large $p$ the proof supplies a fixed pair passing these tests, so the first passing pair has bounded indices. This is a mathematical definition, without a claim of decidability of the predicates. For an all-speed definition one may choose the earlier path of round 2 if no pair passes, and use the smaller quoted slow-speed bound where needed.

## Referee checks and failures

* **REFUTED as a shortcut.** A height bound on the real axis alone does not guarantee a small initial sweep field. The powers in [round 18A](18a-real.md) give a counterexample to using only an integrated first derivative. Here the input error is controlled on complex disks and the actual derivative norm is estimated.
* **Abandoned.** A straight translation to a small gap and a change of scale around an autonomous source. The first incurs a large power of the gap ratio. For the second the weak invariant curve may contain a fractional power at the source. Analyticity of that connection was not proved.
* **Boundary behavior.** Complex continuation along a spiral in the parameter plane in part B specifies only the real analytic function used for the pulses. The real contact trajectories have positive longitudinal gaps before their hits. The corrected path is obtained by a transport equation with the actual data. Nothing is continued as a target solution through contact.
* **Uniformity.** The $\sqrt p$ continuation and the remainder of the reference run cost $e^{o(p)}$ in perturbation amplification. If the accuracy exponent $J$ caused a loss of the width in part E, the choice of a large $J$ could be circular. That width comes from (20.6), the derivative of (20.7), the fixed normalization $10^{10}$ and the limiting exponential in (26.5). All give a common lower bound for each fixed $J$ once $p$ is sufficiently large.

## Ranked HEURISTIC outlook

1. $T/(dP^2)\to\infty$, 75%. A whole set of levels from the two departing arms must split in scaled time. A quadratic family with a genuine early separation would refute this.
2. A lower coefficient above $17$ by strengthening the three-label cost, 60%. A compatible low-cost chronological model would obstruct this approach.
3. C3, $T/d\ge cP^3$, 45%. The amount of radial amplification required to make the present turning sweep possible suggests a length cost. Any subcubic construction refutes it.
4. A subexponential upper, $\log(T/d)=o(P)$, 45%. The order-$p$ sweep pays an exponential factor to cover a narrow analytic interval. A construction avoiding this loss could improve (26.1). An exponential lower bound refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 35%. Its upper half is proved here. Any subexponential construction would refute the remaining lower half.

**Most important missing lemma.** Establish a quantitative cost to split a continuous family of paired material points, even when the split happens before the targets have closed appreciably. The next lower round returns to that question.
