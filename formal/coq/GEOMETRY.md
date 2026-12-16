# Geometry of exact capture in Coq

[Surgery.v](Surgery.v) applies [the original reduction](Reduction.v) and connects the verified parts of the [smooth-curves argument](../../paper/smooth-curves/curves.tex). Its final theorem is **conditional**.

~~~coq
Theorem loop_surgery : LoopSurgery.
Theorem smooth_curves_of_long_reshaping : LongReshaping -> SmoothCurves.
~~~

## What remains to be proved?

**LongReshaping.** After all loops are open, a physical stage must place the remaining family sufficiently close to the ideal shortened arcs in a distant frame. [SurgeryArc.v](SurgeryArc.v) constructs the smooth disjoint reference arcs from the actual long-run data for any chosen positive scale. Their parametrizations are fixed before the tolerance. The long-run duration may depend on that tolerance. The pointwise field estimates need to be integrated with control of first derivatives, and the shortening flow needs to be approximated by realizable motions. [Shear.v](Shear.v) checks the ideal polynomial operations and a cancellation in the turn. It provides only part of this argument.

The proof counts loops in a given decomposition, selects the first hit among all loop components and applies **LoopSurgery** once per loop. At count zero it applies **LongReshaping**, then the [robust landing theorem](RobustLanding.v) and the [analytic sweep](README.md). The remaining premise appears in the theorem type. Printing foundational assumptions alone cannot detect it. See [how to inspect both](README.md#reproduce-and-inspect).

## What is already verified?

| Part of the argument | Checked result |
|---|---|
| Select and cut | [LoopCut.v](LoopCut.v) chooses the ray and gives the physical stage. [CutArcs.v](CutArcs.v) extracts two disjoint smooth endpoint neighborhoods. |
| Complete the set | [CompletedRun.v](CompletedRun.v) constructs a finite enlargement of the survivor set. [CompletedSeparation.v](CompletedSeparation.v) preserves separation even at limiting points. |
| Ordinary labels | [OrdinaryMotion.v](OrdinaryMotion.v) proves smoothness and nonzero velocity at every surviving regular label. It also proves preservation of entire families when no point is struck. |
| Take a long run | [LongRun.v](LongRun.v) gives a common duration threshold and proves that the time-independent coordinate pair separates the original labels. |
| Choose the target | [ShearShorten.v](ShearShorten.v) supplies a finite time and one shear. [RobustLanding.v](RobustLanding.v) gives a tolerance and a distance threshold sufficient for exact capture. |
| Land and sweep | [FarLanding.v](FarLanding.v) proves [two exact capture theorems](#two-exact-capture-theorems) without any reshaping hypothesis. |

## A transverse stop creates two endpoints

Take $p\ge 2$ an integer and $V=1-1/p$. Let the initial family contain a parametrized curve $(x(u),y(u))$ on a neighborhood of $t$ with

$$
x(t)=d>0,\qquad y(t)=0,\qquad y'(t)\ne 0 .
$$

Both coordinates must be differentiable at $t$. Run right for $T=d/(1-V)$, then stand still for $1/V$. Theorem **first_cut** proves all of the following for this one path.

- The point starting at $(d,0)$ meets the pursuer for the first time at $T$.
- Every candidate in the given family is either caught or ends the maneuver in the explicit survivor set, measured relative to the pursuer.
- Sequences of actual surviving targets from the two sides of the crossing approach the points

$$
 E_\pm=(-V,\ \pm\sqrt{1-V^2}).
$$

- These points are distinct. Neither belongs to the actual survivor set after the wait. The squared distance between them is $4(1-V^2)$, giving the exact separation $\sqrt 3$ at speed $1/2$ in [the illustrated example](../../paper/smooth-curves/#a-ray-that-hits-the-boundary-three-times).

The set can be enlarged by the two limit points to study the completed front. This never continues a captured target's trajectory past its collision. The statement is local and permits unrelated crossings on the same ray. [LoopCut.v](LoopCut.v) now supplies the ray. [LoopOpening.v](LoopOpening.v) proves that the whole completed loop is an embedded smooth arc.

### Why the stop time matters

Write $\rho=\sqrt{x^2+y^2}$. For $y\ne0$ put

$$
 A=|y|^{1/p}(\rho+x)^V,\qquad B=x+V\rho-(1-V^2)T .
$$

At the stopping crossing the transverse derivative gives $|x-d|\le L|y|$ locally. Consequently $B=O(|y|)$ and $B/A\to0$. In [ScaleLimits.v](ScaleLimits.v) the small-scale limits follow from integer powers on the punctured domain. [TransverseSides.v](TransverseSides.v) supplies sequences with each sign. [ChartLimit.v](ChartLimit.v) proves the directional limit. Before the wait, the range goes to zero. Adding one unit of range preserves direction and gives the two points above.

If the run instead continues past this crossing, $T>d/(1-V)$, the limits from the two sides coincide. [Earlier.v](Earlier.v) and **earlier_side_limit** prove that after adding one unit of range the common point is

$$
 \left(\frac{(1+V)d-(1-V^2)T}{1-V}-1,\ 0\right).
$$

This establishes continuity at the earlier crossing. [BackCompletion.v](BackCompletion.v) strengthens this to a smooth regular extension in the signed odd-root parameter at a transverse crossing.

## From a list of maneuvers to exact capture

[Curves, pages 2–3](../../paper/smooth-curves/curves.pdf) give a formula for the straight flow. The Coq proof handles an arbitrary initial set, arbitrary nonnegative duration and either sign of the transverse coordinate.

| Step | Checked result |
|---|---|
| [StraightRun.v](StraightRun.v) | A rightward run catches exactly the points with $y=0$ and $0\le x\le(1-V)T$. Every other point has the unique relative endpoint runEnd. Distances between survivors cannot decrease. |
| [GlobalInverse.v](GlobalInverse.v) and [SignedChart.v](SignedChart.v) | The scalar chart has a globally defined positive inverse, including negative values of $B/A$. The initial signed coordinates recover the original point exactly. |
| [Waiting.v](Waiting.v) | A wait of length $T$ adds $VT$ to each positive range. The map is injective and does not decrease separation. |
| [Prefix.v](Prefix.v) and [SimilarStage.v](SimilarStage.v) | Stages compose with additive durations. Direction changes, common scaling and the target derivative at internal joins are checked. |
| [Flatten.v](Flatten.v) | Given a positive polar graph with bounds $B$ through order $j$, waiting $2B/(V\varepsilon)$ and rescaling makes the normalized radius differ from one by at most $\varepsilon$ through that order. The positive interpolating graph is constructed in [RadialGlue.v](RadialGlue.v). |

In Maneuvers.v a move is either a unit-speed run in direction $(c,d)$ for time $T$ or a wait for $T$. Validity requires $T\ge0$ and unit direction for runs. The function **positions** updates the set of relative offsets by the explicit formulas. The predicate **Lands** asks whether the resulting set lies in a rotated, positively scaled copy of a sufficiently small graph. It contains no assumed target trajectories or successful pursuit paths.

For each $\delta>0$, **finite_landing_capture** gives a threshold depending on $p,\delta$. If a valid list of total duration $L$ lands on such a graph at scale $s>0$, one path catches the initial set for every prescribed $0<v\le V$ with deadline at most

$$
 \frac{V}{v}\bigl(L+s p(1+\delta)\bigr).
$$

The path is retimed for the prescribed speed. The final sweep is the [checked analytic construction](README.md). The condition that would suffice for all curves is called **FiniteLanding**. No proof is given that every allowed family admits such a list. The paper also uses continuously turning paths. Replacing those by finitely many straight motions would require a stability argument in the appropriate derivatives. One can instead work directly with the more general Stage interface.

## An unconditional result for finite sets

[FiniteLabels.v](FiniteLabels.v) proves **finite_set_capture** for every finite set of starting points and every $0<v<1$. For $n$ points at distance at most $R$ from the origin, choose $p=\lceil 1/(1-v)\rceil$ and $V=1-1/p$. The checked bound in **finite_labels_deadline** is

$$
 T=\frac{V}{v}\,pR\,\frac{(2p)^n-1}{2p-1}.
$$

At normalized speed a run lasting $pR$ toward one remaining candidate catches it. The other candidates are at distance at most $2pR$ at the end. Iterating this estimate gives the displayed geometric sum. The bound grows with $n$, so a limiting argument with denser finite samples does not establish the theorem for curves.

## The last straight approach

Use $t=\tan(\theta/2)$ for the bearing $\theta$. The position at radius $r$ is $r(1-t^2,2t)/(1+t^2)$. In [StereoDef.v](StereoDef.v) the family named **cone** takes $t=(hx)^p$ with $0\le x\le1$ and $h>0$. This is a radial graph. It does not fill the interior of an angular sector.

- [Stereo.v](Stereo.v) proves **stereo_run_iff**. A run for time $p$ from a graph with positive normalized radius $f(x)=1+xw(x)$ catches the initial label $x=0$. The output set is exactly the image of $0<x\le1$ in the signed chart.
- [DivideZero.v](DivideZero.v) proves that the function $w$ can be chosen with bounds through order $j$ when $f$ has bounds through order $j+1$ and $f(0)=1$. This includes the value and derivatives at zero.
- [JetBounds.v](JetBounds.v) supplies finite-order estimates for multiplication, reciprocals and composition. [SegmentInverse.v](SegmentInverse.v) verifies the derivative of the increasing inverse at both endpoints.
- [GraphInverse.v](GraphInverse.v) proves **straighten**. At any positive integer order, every sufficiently small perturbation of $x\mapsto(x,0)$ through the origin lies on a graph within the requested tolerance after scaling by its horizontal endpoint.
- [LandingBounds.v](LandingBounds.v) proves simultaneous bounds on the amplitude and the regularized ratio that enters the inverse chart. [LandingRate.v](LandingRate.v) and [LandingChart.v](LandingChart.v) transfer them through the inverse and rotation. The derivative estimates include $x=0$.
- [Landing.v](Landing.v) proves **narrow_landing**. For every integer $p\ge2$ and every tolerance $\varepsilon>0$ there is $H>0$ such that **every** cone with $0<h\le H$ and positive radius having finite bounds through order $p+3$ can be prepared for the sweep. The width is chosen before the radius or its derivative bounds.

To see why that quantifier order works, let $B$ bound the radius and its derivatives, including order zero. First add $2B/h^2$ to every radius by waiting and normalize by the new radius at zero. The result differs from one by at most $h^2$ through order $p+3$. Dividing the difference by $x$ costs one derivative. In the straight-run chart the extra factor $1/h$ then leaves an error bounded by a constant times $h$ through order $p+2$. The proof uses the continuous extension for estimates and the actual set of uncaught labels for the physical stage.

## From separated projections to radial graphs

[FarArcs.v](FarArcs.v) proves **far_projection** for finitely many parametrized arcs $(R+X(u),Y(u))$ with $0\le u\le1$. Suppose all offsets and their first derivatives have absolute value at most $M$, that $Y'\ge g>0$, and that the closed vertical ranges of different arcs are separated by at least $g$. There is a distance threshold depending only on $M,g$ and the requested bearing width. At every larger distance, the true bearings can serve as disjoint graph coordinates after a common rotation.

[Bearing.v](Bearing.v) bounds the errors for the half-angle tangent and its derivative. [RotateBearing.v](RotateBearing.v) moves all bearings into the requested positive interval. [PolarSmooth.v](PolarSmooth.v) controls the range and [ArcGraph.v](ArcGraph.v) changes parameters by an increasing inverse. Finally **glue_radii** in [RadialGlue.v](RadialGlue.v) gives one positive radius agreeing with every piece, including both endpoints. The pieces may use different higher derivative bounds. Every added point is auxiliary, so a successful path for the enlarged graph suffices for the original family.

## Two exact capture theorems

For each fixed $0<v<1$, choose $p=\lceil 1/(1-v)\rceil$. [FarLanding.v](FarLanding.v) proves two results with no geometric preparation assumed.

- **narrow_exact_capture** supplies $H>0$ for every positive radial graph in the half-angle coordinates above, of order $p+3$ and width parameter $h\le H$.
- **far_exact_capture** gives $R_{\min}$ for each $M\ge1$ and $g>0$. Take any $R\ge R_{\min}$ and any finite family satisfying the projection conditions above with finite coordinate bounds through order $p+3$. One predetermined path catches every label by a common finite deadline.

Both conclusions use [ExactBy](Consequences.v), including uniqueness of first contact time and impossibility of continued avoidance. The deadlines may vary with the family. The proof uses the fact that $x\mapsto x^p$ is onto the closed unit interval, so converting the interpolated radius to the landing parameter loses no labels.

[Oscillation.v](Oscillation.v) checks a concrete example. Consider the single arc

$$
u\longmapsto \left(R+\frac{\sin(Nu)}{N},u\right),\qquad 0\le u\le1,\quad N\ge 1 .
$$

Here $M=g=1$ works for every frequency $N$. The slope in the first coordinate is bounded by one and the second-coordinate derivative is one. Each arc is smooth. For every $N\ge\pi/2$, **large_second_derivative** gives a parameter at which the second derivative of the first coordinate equals $-N$. Nevertheless **uniform_oscillations** gives the **same range threshold** for every real frequency $N\ge1$ at each fixed speed. It also proves membership in the original smooth-curves class. The path and deadline may depend on the known arc.

The conditional theorem **geometry_of_far_placement** shows precisely what would suffice for arbitrary curves. For each family and $p$ one must obtain physical stages at arbitrarily large relative range with the same $M,g$, up to a common rotation and positive scaling. **FarPlacement is still unproved.** As in [Boundary.v](Boundary.v), a stage may already catch all labels. This implication alone gives no method to construct the stage.

## Selecting a first cut and a shortening target

[CriticalValues.v](CriticalValues.v) proves a one-dimensional regular-value result. [RayFamily.v](RayFamily.v) extracts a common open set of slopes missing endpoints and meeting all components transversely. The ray has finitely many crossings. A point of largest radius on a loop supplies an open interval of candidate directions in [LoopRay.v](LoopRay.v), including when the maximum falls at the seam.

[LoopCut.v](LoopCut.v) proves **first_loop_stage**. Choose a subfamily containing a loop, for instance the union of all loops. The path stops at the first intersection in this subfamily, may catch earlier labels outside it, and then waits. The proof checks the stage in the original coordinates. The only label caught from the chosen subfamily is the selected crossing.

[ShearShorten.v](ShearShorten.v) treats a separate step later in the manuscript. Given finitely many parametrized arcs with distinct base points and nonzero initial tangents, one linear shear and one finite shortening time give the required strict projections, allowing each parameter to be reversed. [ArcStability.v](ArcStability.v) shows that the result survives sufficiently small perturbations of positions and first derivatives. Restricting to short parameter intervals describes the desired image of an ideal flow. Discarding the other starting labels would invalidate a pursuit proof. A physical realization for the entire family remains necessary.

## Smooth extension at the stopping crossing

[StopCompletion.v](StopCompletion.v) proves **smooth_stop** at any positive crossing of a family transverse to the horizontal axis. [CrossingInverse.v](CrossingInverse.v) first makes the transverse coordinate a local parameter. [StopParam.v](StopParam.v) then uses $y=\sigma e(t-1/2)^p$ for $\sigma=\pm1$ and $e>0$. The side $t>1/2$ covers a punctured one-sided neighborhood of the crossing. This change of parameter makes both initial coordinate derivatives zero at $t=1/2$.

[StopScale.v](StopScale.v) writes the extended scale as $A=(t-1/2)a(t)$ with $a$ smooth and strictly positive. The numerator $B$ vanishes at the stop and has zero derivative there. [DivideInterior.v](DivideInterior.v) gives a smooth quotient $g=B/(t-1/2)$ with $g(1/2)=0$. Thus $g/a$ extends the required ratio. [StopChart.v](StopChart.v) now supplies every input to [SmoothWait.v](SmoothWait.v). The completed endpoint has a nonzero tangent, and for $t>1/2$ the formula agrees exactly with a physical survivor.

## The moving frame

[MovingFrame.v](MovingFrame.v) verifies equation (3) in both directions and constructs a finite physical clock for each of the three control pairs in the draft. For $\nu=v/(1+v)$ these pairs are $(0,0),(1,1),(1/\nu,0)$. **frame_prepares** converts a family of solutions of the offset equations into a single admissible pursuit stage. It requires a solution for each input label with $1+X/R>0$ throughout the prescribed interval.

[FrameBounds.v](FrameBounds.v) checks the approximation

$$
(X',Y')=(\beta Y,-\beta X+Y)+\frac1R(-Y^2/2,-XY)+E.
$$

For $|X|,|Y|\le M\le R/2$, each component of $E$ is bounded by $6M^3/R^2$. Its derivative along a differentiable family of offsets, at fixed $R$, is bounded by $16M^2(|dX|+|dY|)/R^2$. These local bounds do not yet give the integrated estimates on the trajectories over the growing time intervals in the draft.

## The two kinds of crossing

[CutArcs.v](CutArcs.v) proves **first_loop_arcs**. After the transverse stop, two disjoint compact neighborhoods of the new endpoints are embedded arcs under the definition in [Main.v](Main.v). Every point on these arcs except the added endpoints belongs to the actual physical survivor set. The result uses a strictly monotone projection onto the tangent in [LocalArc.v](LocalArc.v). These neighborhoods alone need not contain the rest of the loop.

For an earlier hit the parameter must include both signs. Write $n=2p-1$, $c=1-V$ and let $b<0$ be the terminal value of the straight-run coordinate. Choose a signed parameter $w$ such that $y=e w^n$ with $e>0$. Then the signed invariant $G$ is smooth with positive derivative at zero, as shown in [BackParam.v](BackParam.v). To invert the chart, solve

$$
cK^{n+1}+2bK=(1+V)G^2,\qquad K>0.
$$

[BackRoot.v](BackRoot.v) normalizes $K$ by $(-2b/c)^{1/n}$ and inverts $z\mapsto z^{n+1}-z$ on an interval extending below one. The positive root exists, is unique and depends smoothly on the data, including when $G=0$. [BackChart.v](BackChart.v) identifies the survivor position with

$$
\left(\frac{G^2/K-K^n}{2},\,G K^{p-1}\right).
$$

[BackWait.v](BackWait.v) proves regularity before and after waiting. Finally **smooth_earlier** in [BackCompletion.v](BackCompletion.v) verifies agreement on both punctured sides and identifies the auxiliary point. It gives one smooth chart through the earlier hit. Its restriction to a sufficiently short closed interval is an embedded arc.

## From local charts to a completed set

A limiting output keeps its original label in [CompletedSeparation.v](CompletedSeparation.v). Taking limits of the noncontraction inequality shows that two distinct sources cannot have the same limiting output. In particular, a point added for a captured source cannot already be the output of any genuine survivor.

For a regular ray, **complete_run** in [CompletedRun.v](CompletedRun.v) gives a physical stage for the full family. Its output set consists of all physical survivors and a finite list of auxiliary points without repetitions. Each source is represented, the range of every output is at least one after waiting, and each auxiliary point is witnessed by a sequence of actual survivors. The theorem makes no assumption that the enlarged set is a globally parametrized family of curves.

For a surviving label, the three ordinary charts are [off the axis](OffAxis.v), [near the negative axis](BackOrdinary.v) and [ahead of the stop](FrontChart.v). [RegularMotion.v](RegularMotion.v) compares tangent speeds by taking a limit of the chord inequality. [OrdinaryMotion.v](OrdinaryMotion.v) combines the results. In particular **ordinary_family** proves that a whole finite family remains in the formal input class if the run strikes none of its labels. Only the physical trace needs to be safe, so a smooth extension beyond an endpoint may intersect the struck segment.

## How the physical approximation is specified

[LongRun.v](LongRun.v) fixes one regular direction and a threshold $T_0$ for which all terminal values $b$ are negative whenever $T>T_0$. The same data pair $(b_0,G)$ works for every such duration. Its injectivity follows by evaluating the common inverse formula at one sufficiently late time and applying separation to limiting outputs. This argument uses a wait to check separation. The actual long-run stage in **generic_long_run** ends before that wait.

[Tracking.v](Tracking.v) requires the ideal arcs to parametrize the full image

$$
\left(-mG,\frac{m b_0}{1-V}\right),\qquad m>0.
$$

The scale and the arcs are fixed before the requested shear, shortening time, tolerance and minimum range. For a label at parameter $u$, the ideal output is the shear of the point at parameter $e^{-\tau}u$. If orientation is reversed, the same reversal is made on both sides of the comparison. The actual physical stage must transport each label of the completed long-run set to the matched point of an actual approximating arc. All labels must survive that stage, including auxiliary points used in the completion.

**tracked_preparation** verifies that these data give the needed physical stage and the first-order comparison. This closes a logical loophole in using the weaker **Prepared** interface alone, which permits a stage to catch every label and leave the output unused. The existence of the tracked motion is part of **LongReshaping** and remains open. Once it is supplied, **robust_landing** uses one positive tolerance for the entire family. From there through first contact all steps are exact.

## One parameter for several earlier hits

[PowerParameters.v](PowerParameters.v) proves **simultaneous_powers** and **power_interval**. Given any finite list of earlier hit parameters, a single smooth increasing bijection can be chosen with a prescribed order at every preimage of a hit. Start with the identity on the original interval. If the current parameter of the next hit is $a$, precompose the current map with

$$
u\longmapsto a+u^{2p-1}.
$$

Use the inverse images of the old interval endpoints as the new interval endpoints. The map has nonzero derivative except at zero. Earlier prescribed orders therefore persist under the new composition, and the new hit has order exactly $2p-1$. After affine rescaling, **power_interval** maps $[0,1]$ onto the original parameter interval. Its derivative is strictly positive at every interior parameter away from the listed hits.

For a smooth transverse ordinate, **transverse_power** verifies the factorization

$$
y(q(u))=(u-u_i)^{2p-1}h(u),\qquad y'(q(u_i))h(u_i)>0.
$$

The factor $h$ is smooth on $(0,1)$. This gives the same parameter $q$ at all crossings, even for a highly folded arc.

## Global parametrization and loop count

[Intrinsic.v](Intrinsic.v) transfers transversality and endpoint exclusion between parametrizations. [ArcCompletion.v](ArcCompletion.v) proves global regularity and exact coverage for each arc. To connect the new parameter with [BackCompletion.v](BackCompletion.v), take a smooth signed odd root of the nonzero factor $h$ near each hit. Use a slightly larger interval at the outset so the original endpoints have smooth neighborhoods.

For the loop that is opened, the selected hit is its only struck point. [Unwrap.v](Unwrap.v) starts its periodic parametrization at that hit, including when it is the old seam. [LoopCompression.v](LoopCompression.v) uses the fraction of the period

$$
\phi(u)=\frac{u^p}{u^p+(1-u)^p},\qquad 0\le u\le1 .
$$

Its derivative is positive in the interior. Both endpoint approaches have order $p$, matching the two stopping charts. Use the smooth chart to extend across each endpoint. The physical trajectory of the stopped label ends at contact.

[LoopOpening.v](LoopOpening.v) proves global coverage and injectivity. Both endpoints have the same source label, so the proof uses their explicit positive gap as well as separation for distinct labels.

[Surgery.v](Surgery.v) inducts over a tagged decomposition with a complementary family. In each recursive call the same ambient ray and separation estimates remain available. The count drops by one if the selected point belongs to a loop in the current subfamily and stays unchanged otherwise. The selected point belongs to a marked loop in the full family. This proves **loop_surgery** for exactly the proposition in [Reduction.v](Reduction.v).

## Physical and polynomial approximations

[Reshape.v](Reshape.v) gives a more detailed reduction. [Shortening.v](Shortening.v) proves the third premise. [SwapBalancing.v](SwapBalancing.v) and [SwapKicks.v](SwapKicks.v) reduce the other two to a shared turn and stretch operation.

~~~coq
Theorem smooth_curves_of_motions :
    Balancing -> KickMotions -> ApproximateShortening -> SmoothCurves.
~~~

- [ProfileLaunch.v](ProfileLaunch.v) gives uniform first-derivative control of the actual long-run data. Balancing asks to recover the fixed reference shape at arbitrarily large relative range.
- [CriticalRun.v](CriticalRun.v) solves an equal-speed straight run exactly. [AxialStretch.v](AxialStretch.v) realizes the axial stretch with uniform first-derivative control even for unbounded stretch factors.
- [HamDecomp.v](HamDecomp.v) splits a polynomial Hamiltonian into powers of linear forms. [HamTracking.v](HamTracking.v) controls accumulation of errors on positions and tangent vectors. [ShortenIdeal.v](ShortenIdeal.v) uses a polynomial approximation hypothesis on the original arcs to obtain one finite word for the entire family.
- [FrameShift.v](FrameShift.v) realizes translations by changing the reference center. [WordComposition.v](WordComposition.v) composes admissible paths and keeps track of scales, rotations and each surviving label.

First choose the reference arcs, then the ideal word at half the requested error. The physical approximation of that word sets an input tolerance and minimum range. Only then choose the long-run duration. **physical_reshaping** checks these quantifiers and follows the same labels through both stages, including any reversed parametrizations.

[ShortenExtension.v](ShortenExtension.v) constructs a Hamiltonian on the entire plane from local graphs and rectangular cutoffs. [TensorDensity.v](TensorDensity.v) obtains the polynomial approximation by approximating one-dimensional factors through their third derivatives. The resulting bound on the lifted field is independent of the accuracy requested later.

[StraightTurnProof.v](StraightTurnProof.v) replaces the rotating turn in the manuscript with a single straight run. [TurnCancellation.v](TurnCancellation.v) proves exact transverse cancellation to second order at the center. The scaled estimates must also control the neighboring labels.
