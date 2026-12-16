# Exact capture in Coq

**Coq 8.20.1 · 15 December 2026 · Exact capture proved for all fixed speeds $0<v<1$**

[Capture.v](Capture.v) proves the full theorem in [Main.v](Main.v). Given a finite disjoint union of smooth compact embedded arcs and simple closed curves avoiding the origin, the pursuer can choose **one path and one finite deadline** before the initial point is known. The path may depend on the family and the known speed. It catches each target exactly. There is no general numerical deadline here.

~~~coq
Theorem long_reshaping : LongReshaping.
Theorem geometry_step : GeometryStep.
Theorem smooth_curves : SmoothCurves.
Theorem exact_capture (C:Family) (v:R) (family:FamilyOfCurves C) (speed:0<v<1) :
    exists T:R, ExactBy v C T.
~~~

**For a direct check of the original game, read [Directions.v](Directions.v).** Its theorem statement uses only real coordinates, elementary functions and derivatives. It displays the speed bound, the quantifier over every starting angle, strict separation before contact and equality at contact.

[Circle.v](Circle.v) applies the general theorem to every circle of positive radius centered at the origin, and to any finite list of such radii. [Threshold.v](Threshold.v) permits an arbitrary subset of the smooth family and the origin. If that subset contains at least one nonzero point, the condition $v<1$ is necessary and sufficient among positive speeds.

The [geometry guide](GEOMETRY.md) traces the proof from the first loop cut to physical reshaping and the final sweep. The formal proof differs from the [manuscript](../../paper/smooth-curves/curves.tex). In particular it uses a straight turn with an exact cancellation, a graph-based construction of the Hamiltonian, and a modified transport proof. See [how to reproduce the checks](#reproduce-and-inspect).

## Analytic results

**Start with [Analysis.v](Analysis.v), [Consequences.v](Consequences.v) and [Sharper.v](Sharper.v).** The following are checked theorem types. The proposition AnalysisStep is defined in [Main.v](Main.v).

~~~coq
Theorem analysis_step : AnalysisStep.

Theorem small_graph_sweep (p:nat) (hp:(2<=p)%nat) :
  exists e:R, 0<e /\ forall f0, SmallGraph p e f0 ->
    exists T, 0<T<=2*INR p /\ WinsWithin (normalized p) (Graph f0) T.

Theorem smooth_curves_of_geometry : GeometryStep -> SmoothCurves.
~~~

In Coq, INR converts a natural number into a real. The logical prefix of all project modules is Snitch.

## What the proofs give

For every integer $p\ge2$, let $V=1-1/p$. For sufficiently small $f_0$ on $[0,1]$ with $f_0(0)=0$, a single pursuer starting at the origin catches every possible starting point $(x,f_0(x))$ by time $2p$. Smallness is imposed on **each** derivative through order $p+2$, including the value, with derivatives defined across the endpoints. The threshold is chosen before the graph. The pursuer may depend on the graph and speed. The graph is in local units with horizontal extent one.

The stronger results in Sharper.v are as follows.

| Result | Meaning |
|---|---|
| near_optimal_sweep | For any $\delta>0$, a threshold depending on $p,\delta$ suffices to give $p\le T\le p(1+\delta)$ at speed $V$. |
| normalized_lower_bound | Every strategy that catches the entire graph at speed $V$ needs $T\ge p$. No smallness hypothesis is needed for this lower bound. |
| sm_lip_inclusion in InitialLip.v | The original small $C^{p+2}$ hypothesis implies the small $C^{p+1,1}$ hypothesis used for the stronger bound. |
| every_speed_lip | For every real $0<v<1$ and $\delta>0$, all sufficiently small $C^{p+1,1}$ graphs admit a single pursuer and deadline with the bounds below. |
| capture_subset | A subset of a rotated and scaled graph inherits exact capture with the deadline multiplied by the length scale. This permits gaps and omission of the origin. |

Here $C^{p+1,1}$ means $p+1$ continuous derivatives with the last derivative Lipschitz. SmallLipGraph requires the absolute values through order $p+1$ and the Lipschitz constant of the last derivative to be at most the same positive threshold. It does not require a pointwise derivative of order $p+2$.

For general speed set $p=\lceil1/(1-v)\rceil$. Coq proves

$$
\frac{1}{1-v}\ \le T\ \le\ \frac{(1+\delta)(p-1)}{v}.
$$

This uses the same trajectory at times $kt$ with $k=v/V\in(0,1]$ for both pursuer and target. The elapsed time grows by $1/k$. The upper bound approaches the lower bound when $v=V$ and $\delta$ tends to zero, with the permitted graph size shrinking. At intermediate speeds the slowdown may leave a gap. No claim of optimality is made there, or for one fixed nonzero graph as $\delta$ varies.

## What exact capture means

Model.v uses real pairs and paths on real time. The pursuer satisfies $H(0)=0$ and the unit-speed chord bound

$$
\|H(t)-H(s)\|^2\le(t-s)^2,\qquad 0\le s\le t\le T .
$$

The manuscript uses absolute continuity and a speed bound almost everywhere. The usual equivalence with the chord formulation is external to this project. The formal hypothesis permits turns and waits.

The order in WinsWithin is $\exists H\ \forall x\in C\ \exists S\ \exists b\in[0,T]$. FirstHit requires $S(0)=x$, $0\le b$, continuity through $b$, strict separation from $H$ on $[0,b)$, the outward differential equation

$$
S'(t)=v\frac{S(t)-H(t)}{\|S(t)-H(t)\|}\qquad(0<t<b),
$$

and **equality** $S(b)=H(b)$. The initial label at the origin is caught at time zero. The equation is never imposed at collision.

Consequences.ExactBy retains a first-hit witness for each label and proves, for the **same** pursuer, uniqueness of any first-hit time within the deadline and impossibility of avoiding contact through the witnessed time. This guards against vacuity or a favorable choice among ODE solutions. The proof uses Uniqueness.v.

## How the analytic proof works

This is a proof of the stated analytic obligation by a modified argument. It does not certify every intermediate assertion of the manuscript. In particular, it works on the spatial real line, uses $C^{1,1}$ control of the transformed field in space, and contracts in the uniform norm on values. The paper uses a spatial cutoff, $C^2$ estimates and a $C^1$ contraction.

### 1. Transform the initial graph

Put $p=n+1$, $w=x-a$ and $\mu=p-1$. The transform is

$$
D_a F=\frac1{p!}\partial_x^p(w^{p-1}F).
$$

Transform.weighted_transform expresses this using actual successive derivatives on either open side of the anchor. It does not require dividing by zero at the anchor. Initial.v and InitialLip.v apply the transform to $f_0$ at $a=0$, estimate the result and extend it to a bounded $C^{1,1}$ function $i$ on the real line. The extension tapers the first derivative and takes a primitive. The resulting bound is $C_p e$ for an input threshold $e$.

Analysis.transformed_data_control admits yet another input condition. A continuous $f_0$ with $f_0(0)=0$ suffices when the weighted derivative on $(0,1)$ has a sufficiently small global $C^{1,1}$ extension. Continuity alone would not suffice. The size of the resulting slope field can be constrained below any prescribed positive cap.

### 2. Recover the inverse transform from weighted averages

Define $C_p=h$ and, for $j=p-1,\ldots,0$,

$$
C_j(x,a)=(j+1)\int_0^1 t^j C_{j+1}(a+t(x-a),a)\,dt .
$$

The mass of each kernel is one. At the diagonal all entries equal $h(a,a)$. With $A=w\partial_x$, their basic differential relation is

$$
A C_j=(j+1)(C_{j+1}-C_j).
$$

Set $M=C_0$ and $q=C_1$. The recurrence implies $\partial_x(wM)=q$ and $D_a(wM)=h$. The proof obtains the needed inverse identities directly. It does not depend on a separate formal equality with both single-integral beta kernels printed in equation (9).

The mixed identity proved in Mixed.mixed_zero is

$$
w\partial_a M=w C_0[h_a]+p(M-h(a,a)).
$$

Here $C_0[h_a]$ denotes the same averaging chain applied to $h_a$. The derivative in the anchor includes the motion of the integration line. The proof accounts for it before iteration, so it does not assume that $\partial_x h_a$ exists. The averages of continuous input have the required off-diagonal derivatives. See AverageEuler.v, Average.v, Means.v, Mixed.v and Stack.v.

### 3. Control the moving singularity

Let

$$
 B=1-\frac{\sqrt{1+q(a,a)^2}}{\sqrt{1+M^2}},\qquad Q=q-M,
 \qquad U=-\mu B,\qquad G=\mu\big([D_a,B]Q-pB D_a M\big).
$$

Away from $w=0$, the operator $p!wD_a$ is $A(A+1)\cdots(A+p-1)$. EulerProduct.v isolates the commutator. Its terms only require derivatives of $Q$ of order strictly below $p$. Terms with a derivative of $B$ have a factor that vanishes on the diagonal. The other factor, a weighted derivative of $Q$, also vanishes there. The $B D_a M$ terms have the same double vanishing. The estimates avoid any assumption of an extra bounded derivative at the top order.

AnalysisBase.Reg bounds the function, its spatial derivative and the spatial Lipschitz constant of that derivative by $m$ on $\mathbb R\times[0,3/2]$. The function and its spatial derivative must also be jointly continuous on their extensions. Algebra.reg_quot gives a bound $14ab$ for division of the product of two diagonally vanishing fields by $w$, when their regularity bounds are $a,b$. The value at the diagonal is zero and the extension has the proved derivative there. Total real division in Coq assigns a value at zero. The proof verifies that the chosen value is compatible with this extension.

Stack.stack_bounds proves existence of $K\ge1$, depending only on $p$. On the ball of radius $0<m\le1$ the bounds are

| Quantity | Bound |
|---|---|
| Spatial regularity of $U(h)$ | $Km^2$ |
| Spatial regularity of $G(h)$ | $Km^3$ |
| Uniform difference of the drifts for inputs at distance at most $\eta$ | $Km\eta$ |
| Uniform difference of the sources | $Km^2\eta$ |

The constants are sufficient for existence. This package does not provide a practically optimized numerical smallness threshold.

### 4. Construct the solution and check the contraction

For fixed $u,G$ solve $f_a+u f_x=G$ with $f(x,0)=i(x)$. Evolution.frozen_exists assumes bounds $1/100$ for the drift and $m/100$ for both source and initial field. On a characteristic $X'=u(X,a)$ the proof constructs the value and a candidate derivative using

$$
Y'=G(X,a),\qquad D'=G_x(X,a)-u_x(X,a)D.
$$

A quadratic remainder estimate between pairs of characteristics verifies that $D$ really is the spatial derivative. The files CharEst.v through CharSolve.v prove the necessary existence and estimates. Evolution.frozen_stable bounds the difference between two solutions with the same initial data by $2(e_G+m e_u)$ when source and drift differences are bounded by $e_G,e_u$.

Choose $m$ at most $1/(100(K+n+1))$, reduced further if required. Then $Km^2\le1/100$. Two frozen outputs differ by at most

$$
 2(Km^2\eta+m Km\eta)=4Km^2\eta\le\tfrac14\eta .
$$

Complete.slope_interpolation bounds the derivative difference by $6s$ when the value difference is at most $2s^2$. Consequently the geometric estimates $2(1/4)^j$ on successive values give summable derivative estimates $6(1/2)^j$. The resulting limit belongs to the same regularity ball.

Fixed.field_fixed_point handles a relation whose outputs agree on the time window. It constructs an iteration using pointwise least upper bounds of singleton sets of possible values. Solving once more with the limiting coefficients identifies the limit with a genuine frozen solution. TimeExtension.time_extend supplies time derivatives even at both endpoints. SmallPDE.pde_solution and pde_unique give existence and uniqueness on the controlled ball for the equation $h_a+U(h)h_x=G(h)$. The uniqueness assertion is restricted to that ball and to the time window.

### 5. Reconstruct the graph and catch the labels

Reconstruct.v builds $g(a)=p\int_0^a h(s,s)\,ds$ on the physical window and sets $f(x,a)=g(a)+wM(x,a)$. For $r=f_a$, the mixed identity gives

$$
r-\mu M-pq(a,a)=w C_0[h_a]-p h(a,a).
$$

The last term is constant in space, so the transform kills it. EulerTransport.v and Stack.v prove the full Transformed record. In particular, the transport equation has the sign $h_a-\mu B h_x=G$. Transform.v and Bridge.v remove the kernel ambiguity separately on both sides by continuity and the diagonal value. This recovers the initial graph and the physical PDE $f_a=\mu M+\mu BQ$.

Sweep.v constructs the label motion $z'=-\mu B$ and physical time $dt/da=p\sqrt{1+q(a,a)^2}$. The pursuer has coordinates $(pa,g(a))$. The target has coordinates $(z+\mu a,f(z,a))$ and meets the pursuer at $z=a$. The proof verifies the velocity, first crossing, speed limit and common deadline. The graph is assumed small at time zero. Its persistence through the sweep is proved.

### 6. Improve the deadline

The target's horizontal coordinate at first contact time $b$ is at most $1+Vb$. The pursuer's horizontal speed is at least $1-m^2/2$. Thus

$$
(1-m^2/2)b\le 1+Vb,\qquad (1-pm^2/2)b\le p.
$$

FastSweep.v checks these inequalities, including the time change. Taking $pm^2(1+\delta)/2\le\delta$ suffices for $b\le p(1+\delta)$. Sharper.v imposes a slightly stronger convenient smallness condition and proves the result with a uniform threshold. Conversely, the label at $(1,f_0(1))$ has initial distance at least one. Speed.necessary_time bounds the closing rate by $1-v$ even for a pursuer satisfying only the chord bound. This gives the matching lower bound at the normalized speeds.

## How the two halves fit together

The following equivalence is useful for understanding the interface between the geometry and the sweep.

~~~coq
Analysis.smooth_curves_of_geometry : GeometryStep -> SmoothCurves
Boundary.geometry_of_smooth_curves : SmoothCurves -> GeometryStep
~~~

The first implication uses the new analytic theorem, physical splicing, rotations and scaling, and speed reduction. For the converse, Glue.Stage allows each label either to be caught by the prefix or to end at a point of the prepared graph. A hypothetical winning path can already catch every label. After clamping it for endpoint continuity, one may take the zero graph as unused output. Hence the current geometric interface has the **same logical strength** as the full target. This scope check gives no construction of that prefix. The proof of analysis_step has no dependency on Boundary.v or on either global implication. [Placement.v](Placement.v) also proves the separate FarPlacement statement by constructing the physical stages.

[Surgery.v](Surgery.v) discharges the first premise of [the original reduction](Reduction.v).

~~~coq
Theorem loop_surgery : LoopSurgery.
Theorem smooth_curves_of_long_reshaping : LongReshaping -> SmoothCurves.
~~~

Each completed front has one fewer loop, including when the same run hits several points on an arc. [SurgeryArc.v](SurgeryArc.v) also supplies smooth disjoint reference arcs for any positive scale.

[Capture.v](Capture.v) proves **LongReshaping** using [Reshape.v](Reshape.v). [Tracking.v](Tracking.v) fixes the limiting set from the long-run data and requires transport of every label without contact. The required control is uniform in position and first derivative. For each approximant only finite bounds through order $p+3$ are required. Its duration and distance may depend on the tolerance. [The geometry guide](GEOMETRY.md) explains the verified steps on both sides of this gap.

## Verification record

The reference environment uses Coq 8.20.1 and OCaml 5.3.0. The [automated check](../../.github/workflows/coq.yml) compiles every listed module and runs recursive coqchk verification on the entire development. The checker reported four foundational assumptions across the development.

- Classical_Prop.classic
- FunctionalExtensionality.functional_extensionality_dep
- ClassicalDedekindReals.sig_not_dec
- ClassicalDedekindReals.sig_forall_dec

There were no reported uses of type-in-type, unchecked recursion or assumed positivity. A source scan found no admitted proofs and no local axiom declarations. The code does use hypotheses scoped to intermediate lemmas. The inspection transcript makes the resulting types explicit.

## Reproduce and inspect

Install Coq 8.20.1 with its standard library and GNU Make. From the repository root run

~~~sh
cd formal/coq
coqc --version
make clean
make -j5 verify
~~~

A sequential build also works with make verify. The Makefile generates dependencies via coqdep, compiles the source with coqc, writes the inspection transcript to assumptions.txt and recursively checks all modules with coqchk. It does not download libraries. The build also checks the module list against _CoqProject and compares the reported axioms with [foundations.txt](foundations.txt). This check targets the Coq 8.20.1 summary format. Generated files are ignored by Git.

For a shorter interactive inspection after building, start coqtop with the logical prefix.

~~~sh
coqtop -quiet -Q . Snitch
~~~

~~~coq
From Coq Require Import Reals.
Open Scope R_scope.
From Snitch Require Import Sharper.
Print Main.AnalysisStep.
Check Analysis.analysis_step.
Print Assumptions Analysis.analysis_step.
Check Consequences.small_graph_sweep.
Print Consequences.ExactBy.
Check Sharper.near_optimal_sweep.
Check Sharper.every_speed_lip.
Print Assumptions Sharper.every_speed_lip.
Print Main.GeometryStep.
Check Consequences.geometric_boundary.
From Snitch Require FirstCut Maneuvers FiniteLabels.
Check FirstCut.first_cut.
Print Maneuvers.FiniteLanding.
Check Maneuvers.finite_landing_capture.
From Snitch Require FarLanding LoopCut ShearShorten.
Check LoopCut.first_loop_stage.
Check ShearShorten.shear_shorten_stable.
Check FarLanding.far_exact_capture.
From Snitch Require Oscillation.
Check Oscillation.uniform_oscillations.
Check Oscillation.large_second_derivative.
Print FarLanding.FarPlacement.
Check FarLanding.geometry_of_far_placement.
From Snitch Require PowerParameters Reduction.
Check PowerParameters.power_interval.
Check PowerParameters.transverse_power.
Print Reduction.LoopSurgery.
Print Reduction.LongReshaping.
Check Reduction.smooth_curves_reduction.
Print Assumptions Reduction.smooth_curves_reduction.
From Snitch Require Surgery.
Check Surgery.loop_surgery.
Print Assumptions Surgery.loop_surgery.
Check Surgery.smooth_curves_of_long_reshaping.
Print Assumptions Surgery.smooth_curves_of_long_reshaping.
Check FiniteLabels.finite_set_capture.
From Snitch Require Capture Circle Threshold Directions.
Print Main.SmoothCurves.
Print Consequences.ExactBy.
Check Capture.long_reshaping.
Check Capture.smooth_curves.
Check Capture.exact_capture.
Print Assumptions Capture.exact_capture.
Check Circle.circle_exact_capture.
Check Circle.concentric_exact_capture.
Check Threshold.sharp_threshold.
Check Directions.all_directions.
Print Assumptions Directions.all_directions.
~~~

Inspect.v prints theorem types and foundational dependencies side by side. Read the **type** first. A premise in the type is invisible in the axiom list. The checker summary goes to coqchk.txt and the full inspection goes to assumptions.txt. The verification uses Coq's classical real-number library and functional extensionality. No domain-specific axiom is imported.

The [source manuscript](https://github.com/aravindkarthigeyan/invisible-snitch/blob/631394a0992a84db03e0b994e5a706c24dadc9ea/paper/smooth-curves/curves.tex) is credited to the invisible-snitch contributors under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This Coq development changes the analytic argument and adds the regularity and time refinements. The [repository licenses](../../LICENSE) cover the code and documentation.
