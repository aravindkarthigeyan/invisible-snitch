# Round 4 · Joining several jets, then allowing their nodes to split

**PROVED, continued from [the single-germ result](04a-jets.md).** We give the details of the simultaneous control step. The orders of all jets below are fixed and finite. Constants in this part are not computed.

## Two auxiliary estimates

### Unit-speed approximation with specified endpoint headings

Suppose a fixed-duration, finite-dimensional continuous family of controls of speed at most one on a compact parameter ball aligns a model germ at the central parameter. Here we require continuity in the $L^1$ norm, which the correction family above has. For the model and nearby initial jets its final jets can be approximated uniformly closely by continuous unit-speed controls. They have prescribed common initial and terminal unit headings, depend continuously on parameters, and are piecewise smooth with a common finite Lipschitz bound on their headings.

To see this, subdivide the time interval into equal cells and take the average control in each cell. First shrink each average by a factor $1-\epsilon$ for small $\epsilon>0$. Choose a regular polygon of unit directions whose convex hull contains the disc of radius $1-\epsilon$. The shrunken vector is a convex combination of those directions with continuous weights, by triangulation from the center and expressing the center as their average. In each cell dwell on these directions in a fixed order for the indicated fractions of the cell. Reserve a small fixed fraction of the cell for constant-angular-speed turns through predetermined arcs between headings, including from and to the required headings at the external ends and an agreed cell-boundary heading elsewhere. Each turn has a fixed positive duration even if a dwell is zero. The headings are then uniformly Lipschitz and continuous in the parameters, since only the break times vary.

The primitive of the error in velocity is uniformly small by taking the shrinkage, turn fraction and mesh small. Indeed at cell boundaries the error is at most total time times the sum of shrinkage and twice the turn fraction. Inside cells add twice the mesh. Therefore the absolute positions of Harry are uniformly close. For equal-speed targets initially in a compact neighborhood off zero, relative ranges stay bounded below by their initial values. The integral equation for absolute target position and Grönwall's inequality imply uniform closeness, using the Lipschitz estimate for normalization on this range. The variational equations give the same for each finite jet by induction, since normalization has bounded derivatives of every fixed order on the relevant compact annulus separated from the origin. In particular this controls the angular outputs in any fixed local chart at the output. The approximation fixes its mesh and turns **before** the large parameter in the next step is chosen.

### Backward transport of a ray near Harry

Let a unit-speed path of any finite duration $D$ have continuous, piecewise smooth heading $\phi$ with
$$
 \|\phi'\|_\infty\le C/L,\qquad \int_0^D|\phi'|\,dt\le C. \tag{4.5}
$$
For a fixed compact interval of strictly positive initial ranges and each fixed derivative order $k$, the preimage of the ray along the terminal heading contains a graph of initial angular offsets $\theta-\phi(0)=g(\rho)$ with $\|g\|_{C^k}=O(1/L)$. The estimate is independent of $D$. The graph can be taken continuously in continuous families of the piecewise smooth motions used here.

**Proof.** Reverse time from the end. From terminal radius $b$ on the ray and zero angular offset $y$ the equations are
$$
 \dot y=-\sin y/r+\phi'(D-t),\qquad \dot r=\cos y-1.
$$
Here $r$ denotes range and $y$ is the bearing angle minus the heading. Enlarge the fixed range interval slightly within the positive axis and allow $b$ in a small fixed complex tube around it. As long as $|r-b|$ and $|y|$ stay below fixed sufficiently small tolerances, $\operatorname{Re}((\sin y/y)/r)\ge c_0>0$ with the removable value at zero. Variation of constants, treating the coefficient along the solution as given, implies
$$
 |y(t)|\le \int_0^t e^{-c_0(t-s)}|\phi'(D-s)|\,ds,
 \qquad \|y\|_\infty\le C/(c_0 L),\quad \int |y|\le C/c_0 .
$$
Consequently $|r-b|\le 2\int|y|^2=O(1/L)$. These estimates close the continuation argument for all sufficiently large $L$, uniformly even on this complex tube. Solutions are holomorphic in $b$ by local Picard iteration and continuation along the finite interval. The initial range obtained after backward transport is $b+O(1/L)$, the initial angle offset is $O(1/L)$. By Cauchy the range derivative is $1+O(1/L)$ on a smaller convex tube, hence the range map is injective there by integration along segments. Its image contains a still smaller fixed tube about the original real interval by Rouché on fixed small discs. Composing with its inverse and applying Cauchy proves the asserted bounds including all fixed derivatives. The output is real on the real axis. For a fixed large $L$ continuity in parameters follows from ordinary continuous dependence, including the finite variable durations. One can work with the original vector velocity equation on each piece, or with these angle equations since the angular velocities of the specified turns vary continuously in $L^1$ after extending by zero. The proof uses no lower bound on the fraction of time spent turning.

## Induction on the number of distinct nodes

Suppose several distinct nodes are aligned to their prescribed orders, on the positive horizontal ray after rotation. We will add one further node $P$ of order $j\ge0$. The base case of one node was proved [here](04a-jets.md). We speak of near nodes and the further node only to specify their roles. At this stage no separation in range scale is assumed.

**Step 1. Prepare an adjustable family.** First ensure the bearing $\beta$ of $P$ is neither 0 nor $\pi$. If on an axis, a short horizontal motion at speed strictly less than one keeps all alignments and may be chosen to give $P$ a range distinct from every other. On the positive ray equality of ranges is already impossible, and on the opposite ray the range differences change with nonzero speed. The waiting correction including its order-zero output at $P$ can then give it a small nonzero tilt without disturbing the near jets.

Write $\beta\in(0,2\pi)$ near $P$, and in the complex square-root coordinates let
$$
 \sigma=\sqrt{\rho}\cos(\beta/2),\qquad \eta=\sqrt{\rho}\sin(\beta/2)>0.
$$
We may assume $\sigma$ has nonzero derivative in the front parameter at $P$. After a wait of length $B$ this derivative has numerator
$\rho_\alpha\cos(\beta/2)-(\rho+B)\sin(\beta/2)\beta_\alpha$ over $2\sqrt{\rho+B}$. At most one positive $B$ fails because the curve is regular and both trigonometric factors are nonzero. Take such a wait and use its small transverse controls as in the local correction. Thus for parameters $\xi$ in a small closed ball centered at zero, the near angular jets are **exactly $\xi$**, the ranges in neighborhoods of all near nodes stay in a fixed compact positive interval, and $\eta$ and $|\sigma_\alpha|$ at $P$ stay uniformly positive. All required input jets are bounded. The motion for each parameter uses only the list data. Shrink the parameter ball if necessary.

**Step 2. Separate scales.** Coast horizontally to the right at speed one for time $L$. For now compute only the state of $P$ and its neighborhood. At equal speeds the square root equations give $\sigma$ fixed and
$$
 \eta_L^2-\eta^2+2\sigma^2\log(\eta_L/\eta)=2L .
$$
In particular $\eta_L=\sqrt{2L}+O((\log L)/\sqrt L)$ uniformly, including a first derivative estimate on the error. Indeed $\eta\le\eta_L\le\sqrt{2L+\eta^2}$ gives the value bound, and implicit differentiation divides an $O(1+\log L)$ numerator by $2\eta_L+2\sigma^2/\eta_L$. The relative coordinates are $(\sigma^2-\eta_L^2,2\sigma\eta_L)$. Thus the range is $2L+O(\log L)$, bearing tends to $\pi$ and the tangent tends to a vertical direction, since its second component is $2\sigma_\alpha\sqrt{2L}+O((\log L)/\sqrt L)$ and its first is $O(1+\log L)$. The orientation sign is fixed on the ball. This computation includes an auxiliary tangent even when $j=0$.

Turn smoothly from the horizontal heading to the current bearing of $P$. In the reference clock of (4.1), use $u=\cos\chi\,e+\sin\chi\, e^\perp$ with $\chi$ linearly interpolated from minus the continuous bearing at the start of the turn (near $\pi$) to 0 over $s$-length $1/20$. This gives the correct headings at both ends. The tangent angle relative to the bearing changes by at most $3/40$ by (4.1). All terminal relative tangent angles are in a compact subinterval of $(0,\pi)$ or $(-\pi,0)$ for $L$ sufficiently large. The heading rate in physical time is $O(1/L)$ and its total variation bounded independently of $L$, since the reference range is at least $L$.

Now coast along the new reference bearing at speed one. The reference range and bearing stay constant. For each fixed $L$ the normalized jets of $P$ before this coast lie in a compact set, potentially depending very badly on $L$. By the two-holds estimate of [part A](04a-jets.md), choose one finite $s$-length for the entire parameter ball so the final normalized jets through order $\max(1,j)$ are within $1/L$ of the universal limiting transverse jet of that orientation. There is no need to bound this duration uniformly in $L$. This is exactly why (4.5) needs a bound on total turning in addition to its rate.

**Step 3. Control the far jet.** In fixed model coordinates with range one and reference bearing horizontal, take the limiting transverse jet just obtained. Parametrize its local graph by the oriented tangent coordinate. Apply the single-germ result to align this jet on some fixed model ray, then append the local correction wait for the $j+1$ angular outputs through order $j$. For parameters $\zeta$ on a small closed ball, the model outputs relative to this fixed ray are exactly $\zeta$. The same model prescription acts on nearby jets by using the tangent coordinate of each, which preserves vanishing of jets. The output angles for the actual problem can be measured in this model frame.

Approximate this family by the unit-speed motions above with initial heading horizontal and terminal heading along that model ray. Make the uniform output error less than a quarter of the ball radius. Use this one fixed family after translation, rotation and scaling to the actual reference at the end of step 2. By uniform continuity in the incoming normalized jet, for all sufficiently large $L$ the actual far angular output satisfies
$$
 F_{\rm far}(\xi,\zeta)=\zeta+E_{\rm far}(\xi,\zeta),\qquad
 |E_{\rm far}|<\tfrac12\,\mathrm{radius}(\zeta\text{ ball}).
$$
The terminal heading agrees exactly with the required ray, independently of this approximation error. The whole unit-speed motion starting with the first coast of step 2 has (4.5) uniformly in both parameters. Indeed the two coasts incur no turning cost, the connecting turn was estimated above, and the last model family has fixed bounded total turning and bounded rate in its own units, then scaled by a range at least $L$.

**Step 4. Preserve the near jets and solve simultaneously.** Take $g=g_{\xi,\zeta}$ from the backward estimate for this whole unit-speed motion. At each near node at the *beginning* of step 2 require the jet of $\beta_{\rm near}-g(\rho_{\rm near})$ to vanish to its prescribed order, using the angle about the positive horizontal ray. Collecting the outputs gives
$$
 F_{\rm near}(\xi,\zeta)=\xi+E_{\rm near}(\xi,\zeta),\qquad
 |E_{\rm near}|=O(1/L)
$$
by the chain rule and bounded near input jets. All errors are continuous. Take a single finite $L$ making both errors smaller than their respective ball radii. Brouwer's fixed point theorem on the product of balls, applied to $(-E_{\rm near},-E_{\rm far})$, gives a simultaneous zero. Every near jet then agrees to its required order with a germ on the backward graph (use its own range function). The forward map is smooth near each such germ over this finite time and sends the graph to the final ray. Hence the near angular jets vanish there, as does the far angular jet by construction. This is exact. Approximation estimates were used only to locate a zero. All rays here are positive and ranges stay strictly positive at equal speed. The new aligned configuration admits another local correction wait, completing the induction.

## Uniformity when directions merge

Take any ordered list of $N$ parameters on the unit circle, allowing repetitions. At each distinct node of multiplicity $n_i$ use alignment through order $n_i-1$. Append a local correction wait. Use disjoint angular coordinate intervals about the nodes and a smooth output angle chart about the common ray. For a nearby list replace the angular jet at each node by the successive divided differences of the outgoing angle on the first $1,2,\ldots,n_i$ entries in that group. They are smooth in control coefficients and node parameters even when entries coincide. For clarity the divided difference of order $q$ of a smooth scalar function $f$ at $x_0,\ldots,x_q$ equals
$$
 \int_{\lambda_i\ge0,\ \sum_{i=1}^q\lambda_i\le1}
 f^{(q)}\left(x_0(1-\textstyle\sum_{i=1}^q\lambda_i)
       +\textstyle\sum_{i=1}^q\lambda_i x_i\right)\,d\lambda_1\cdots d\lambda_q.
$$
For $q=0$ use $f(x_0)$. For distinct entries this follows inductively by integrating the last variable to obtain the difference of the two face integrals divided by $x_q-x_0$ and using symmetry in the simplex weights. The integral extends it across repetitions, giving $f^{(q)}(x_0)/q!$ on the diagonal. Simultaneous zero of these successive differences forces zero at every entry by Newton interpolation, extended from distinct entries by continuity (the evaluation identities involve products and sums only).

At the repeated list all these outputs vanish and their control derivative is invertible by the correction lemma and the nonzero factorial factors. The implicit function theorem therefore gives exact simultaneous alignment in an open neighborhood of the list with a **fixed** preparation duration. The list space $(S^1)^N$ is compact. Take a finite subcover and the maximum $A_N$ of the finitely many durations. This proves the assertion used in [the reduction](04-upper.md).

**Hostile checks.** During step 2 the near group need not stay near for arbitrary trial parameters. The backward estimate is applied only to the prescribed path and the terminal ray, and the fixed point enforces the needed initial data. No limit of nearly aligned configurations with divergent preparation times is taken. The proof allows very large finite times and ill-conditioned finite systems. It gives no computable estimate here of $A_N$ as a function of $N$, and no uniform-in-$N$ estimate. None of the shooting parameters depend on which label is real. All steering along a reference label is computed ahead of time from its prescribed initial position.

## HEURISTIC next ranking

1. A quadratic-time successful path forces near-radial alignment of all macroscopically distant surviving labels on a long intermediate interval, 90%. The energy budget and repulsion of transverse separations point this way. An oscillatory example without any common quiet interval would refute it. A quantitative form could give a larger lower bound.
2. C1, $T/d\le \exp(C/(1-v))$, 55%. The nonlinear sweep estimate is consistent with it. The residual counterexample in [part 1](04-upper.md) defeats a general composition estimate. A superexponential lower bound would refute the conjecture.
3. C3, cubic lower bound for the whole circle, 40%. Transverse instability could force many delays. A subcubic construction would refute it. C4 means the witness must use increasing numbers of labels or the continuum.
4. C2, exponential order of growth, 25%. Exact alignment of every finite jet shows that a finite-order obstruction needs quantitative dependence on the order. Either a subexponential construction or a superexponential lower bound would kill C2.

**Most important missing lemma.** Pass from nearly radial alignment to an obstruction for an entire closed front, with estimates uniform in how small the angular support of a surviving subarc can be. Next round returns to the lower bound.
