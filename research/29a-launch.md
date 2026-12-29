# Round 29A · Two launches with a lower bound on their transverse distance

**PROVED.** Take $d=1$, $P=1/(1-v)$ real, and consider any sequence of successful paths with $P\to\infty$, deadline $\le KP^2$, $K\ge1$ fixed. Use physical positions $X=S-H$, ranges $\rho=|X|$, bearings $e=X/\rho$ and $u=H'$. Write
$$
 F=\exp(\pi/\sqrt3),\qquad E=\exp(2\pi/(3\sqrt3)).
$$
Use subsequences throughout, common to all constructions at any fixed choice of losses. Constants depending on these choices, good times and subsequences are not computed.

## A choice of the length of the first interval

Before the first hit let $m_P(s)$ be the minimum over the circle of $\rho(Ps)+s$. It is continuous and nondecreasing, by closing and compactness. At $s=1$ use the left limit if necessary, which is at least 1, since no hit occurs earlier than $P$. There is a unique $b_P\in[0,1]$ with
$$
 m_P(b_P)=b_P+E(1-b_P)=:B_P.
$$
Indeed the right hand side decreases strictly from $E>1=m_P(0)$ to 1. Take $b_P\to b$ and put $B=b+E(1-b)$. Every first hit occurs no earlier than $B_P P$ by the monotone corrected range at $b_P$. Fix
$$
 0<\alpha<\beta<B.
$$
All physical ranges up to $\beta P$ are bounded below by a uniform constant $m>0$ for large indices. Before $b_PP$ use $1-t/P$ and afterwards $B_P-t/P$. If $b=1$ use $\beta<1$ throughout. We may decrease $m$ slightly and allow an additional $P^{1/5}$ in time.

## The radial exclusion beyond time P

For $s\in[\alpha,\beta]$, every unit vector $w$, and fixed $0<c<C<\infty$, the measure of the set of $r\in[c,C]$ for which $rw$ is within $\epsilon$ of the front relative to Harry at $Ps$ tends to zero uniformly as $\epsilon\to0$, $P\to\infty$. In fact every Hausdorff limit of nonempty such compact sets is null.

For sequences with limiting $s<1$, use the proof of the small-range observation of [round 9](09-lower.md). More explicitly choose $s_*<1$ larger than the sequence eventually. On disks of radius $(1-s_*)/100$ about successful approximations on the ray, the reverse flow to time zero is holomorphic and contractive relative to the central real solution by [round 5](05-lower.md). The true ranges are at least $1-s_*$ and reverse real errors do not increase. If the limiting set has positive measure, near a density point the limiting analytic map has squared norm identically 1 on the real interval by compactness and the identity theorem. Move the center toward zero in steps of at most $(1-s_*)/500$. Each real solution now starts at time zero at norm $1+o(1)$ by the preceding limit and therefore stays above $(1-s_*)/2$ throughout. The same disks and a subsequence give the same identity on each step. Stop at a positive terminal radius below $(1-s_*)/2$, a contradiction. If necessary start with an even smaller disk to keep the final steps strictly in the interior.

Now take a sequence $s_P\to s\ge1$ where necessarily $b<1$. Suppose the limiting set $D$ has positive measure. Fix a closed interval $I$ of positive length inside $(b,1)$. At a single time $a_P P$, $a_P\in I$, the true labels approximating the specified radii can be made to have asymptotically common bearings in the following precise sense. Choose a countable dense subset of $D$ and a sequence of approximants to each of its points. For each chosen label the integral of $|u-e|^2$ up to $Ps_P$ is bounded by $2(C+1+\beta)$ by corrected range accounting. Average the sum for the first $\lfloor\sqrt P\rfloor$ labels on $PI$. At some $Pa_P$ that sum is $o(1)$. Pass to a subsequence with $a_P\to a\in I$ and the first bearing converging. Every fixed member of the list has this same limiting bearing there.

Integrate back from the proposed ray at $Ps_P$ to $Pa_P$. At centers in the approximating sets the full intervening range floor is $m-o(1)$. On a fixed small disk about a density point of $D$ we can take the analytic limit as above. The endpoints at $Pa_P$ are bounded by $C+1+\beta$ by closing, giving local uniform bounds. On the nearby part of $D$ this limit lies on the common ray by density, contraction and continuity. Its radii lie in a null set by the preceding case applied at $a_P$ on a compact range interval bounded away from zero. In detail, pass to the Hausdorff limit there of radii within errors tending to zero of that ray, taking the ray in the direction of the first member and errors including the bearing errors of all $\lfloor\sqrt P\rfloor$ members and the original position errors. This includes all the chosen limiting radii in the disk, then their closure. One can take approximants with a common vanishing error to the points of $D$ by Hausdorff convergence.

The squared norm of the analytic limit must be constant on the real interval. A nonconstant real analytic function is locally invertible except on a discrete set, so it cannot send a set of positive measure into a null set. Call the constant radius $r_0$. Since $a_P>b_P$ eventually, $r_0\ge B-a$. Step toward zero on the terminal ray as before. At each new center the norm at $Pa_P$ tends to $r_0$, so the intervening range is at least $B-\beta-o(1)$ by closing. The common disk radius can be chosen below $\min(m,B-\beta)/100$. Finitely many steps with analytic continuation of this same norm reach a positive terminal radius below $(B-\beta)/2$, impossible. This proves the radial exclusion. In particular this argument does not continue a time-zero norm identity through a possible zero of a trial trajectory after time $P$.

## Generic launches

Apply [round 9A](09-lower.md) and [9B](09b-limit.md) with $[\alpha,\beta]$ replacing the fixed interval there. We specify every change needed for $\beta\ge1$.

* Use the first-hit label as reference. Its range is bounded by $K$ up to $\beta P$ and the additional window, by G1 and the length bound giving a first-hit time at most $KP/(2v)$, followed by closing. Use $m$ in the derivative bound for the bearing. At $\alpha P$ choose a label $N$ at range $\ge c_\alpha P$ by G1 with $c_\alpha>0$ fixed, for example $\alpha/(4\pi)$. Closing preserves a fixed positive fraction through $\beta P$.
* Take the threshold for $\rho(Ps)+s$ in $[R_0,R_0+1]$ with $R_0=10(K+1+\beta)$. The radial exclusion just proved applies on $[R_0-\beta,R_0+1]$. The first crossing from $N$ on each branch and the quiet-window argument give (9.2) with $h=P^{1/10}$ on good sets of asymptotically full measure.
* In the proof of (9.3) replace the additive 1 in the envelope bound by $\beta$, and the total possible range loss by $\beta$. Since the dyadic levels start at $h\to\infty$, the estimates $D/3\le\rho_0\le2D$ and $\int |u-e_0|^2\le6D$ stay valid. All subsequent constants and (9.3) persist.
* In passing length to the limit, each compact subarc with positive scaled range floor at $t$ survives a fixed positive multiple of $P^2$ thereafter by closing. Thus the analytic comparison of (9.4) is unchanged. The bounded variation, diagonal and uniqueness arguments of 9B use only the just stated properties.

In particular at almost every $s\in(\alpha,\beta)$ there are two occurrences of a common scaled limiting trajectory $Z(t,s)$ with $Z=0$ for $t\le s$, positive range for $s<t\le\beta$ and
$$
 |Z(s+\delta,s)|/\delta\longrightarrow2,\qquad
 |\partial_s Z(t,s)|\ge2\quad(t>s).
$$
We have $u(P\,\cdot)\to u_0$ strongly in $L^2(\alpha,\beta)$, $|u_0|=1$ a.e. Use the maximal-function subsequence in [9C](09c-line.md) for all positive rational tolerances in (9.7). Write $Z_s=Z(\beta,s)$. The late limiting radii $Q(s)$ of [round 15](15-lower.md) satisfy
$$
 |Q(s)-Q(s')|\ge |Z_s-Z_{s'}|>0\qquad(s\ne s').
$$
All bracketing and counting arguments in rounds 15, 23, 25 and 27 now hold through $\beta$. In [round 25](25-lower.md) use the amplification bound $\exp(v\beta P/m)$ up to $\beta P$ instead of $(1-\beta)^{-vP}$. In particular on letting $\alpha\downarrow0,\ \beta\uparrow B$ the limiting normalized deadline is at least
$$
 C_{27} B,\qquad C_{27}=\frac{379919}{22075}. \tag{29.1}
$$

## Special launches on the first part of the interval

Suppose $0<\alpha<b_0<b$ and $b_0<\beta$. At time $Pb_0$ choose a label minimizing corrected range, called the pilot, with subscript $*$. Up to this time its corrected range is at most $B_P$ since $b_0<b_P$ eventually. The strict margin
$$
 B<b_0+E(1-b_0)
$$
is the reason for the choice of crossing. We prove that two nearby material points can be launched in opposite transverse directions.

Let $T$ be the unit tangent of the evolving circle, oriented counterclockwise in material coordinates. Before $\beta P$ the front is a smooth immersed curve in its spatial variable by the positive floor and uniqueness. Write $\psi$ for a continuous angle from $e$ to $T$, initially $\pi/2$. In the clock $d\lambda=dt/\rho$,
$$
 \psi_\lambda=j-\omega,\qquad j=v\sin\psi\cos\psi,\qquad
 \omega=-u\cdot e^\perp,\qquad U=u\cdot e .
$$
Indeed the material derivative vector evolves by $v(I-ee^\top)$ in that clock, and the bearing has angular rate $\omega$. From $U^2+\omega^2\le1$ and $|(1-j^2,2j)|=1+j^2$,
$$
 1-U\ \ge\ \frac{2j(\omega-j)}{1-j^2}
 =\frac{d}{d\lambda}\int_{\sin^2\psi}^1
   \frac{v\,dx}{1-v^2 x(1-x)}. \tag{29.2}
$$
If the label at $Ps$, $\alpha\le s\le b_0$, is within a small physical distance $\ell_0$ of the pilot, its corrected range $y(t)=\rho(t)+t/P$ there is at most $B_P+\ell_0$. Thus up to $Ps$,
$$
 \int(1-U)\,d\lambda=\int\frac{y'(t)}{\rho(t)}\,dt
 \le\log\frac{B_P+\ell_0-b_0}{1-b_0}
 <\log E=\int_0^1\frac{dx}{1-x(1-x)} .
$$
Use $y'\ge0,\ y(0)=1,\ \rho\ge y-b_0$. First choose $\ell_0>0$ small enough for a fixed strict margin. By (29.2), uniform convergence of the integrands as $v\to1$, and continuity from $\pi/2$, there is a fixed $c>0$ with $\sin\psi\ge c$ at $Ps$ on this neighborhood. In using continuity, the integral bound also holds up to every earlier time for the same label. Decreasing $\ell_0$ preserves $c$.

On each side of the pilot at time $Ps$ take the point at physical arclength $\ell_0$ along the material circle, with $\ell_0<1$. Both points occur before the initial antipode along the respective arcs by noncontraction. Along these short arcs the bearing differs from the pilot's by at most $2\ell_0/m$, so choose $\ell_0$ even smaller to ensure transverse displacement from the pilot at least $c\ell_0/2$ in opposite signs relative to $e_*$. This follows by integrating the tangent projection. The selected points are continuous and ordered in $s$ on each branch from the antipode to the pilot. Indeed the length from any fixed material point to the pilot along the given branch is nondecreasing in time, by noncontraction. Their ranges are bounded by $B_P+\ell_0$ up to $Ps$.

The pilot obeys the quiet-window estimate of round 9A by its bounded corrected range and floor. One may discard the last $h/P$ of the indexing interval. Each selected point has an angle away from $e_*$ bounded below, so (9.2) follows directly. The separation of older and younger launches used after (9.2) uses only their bounded ranges up to launch. Hence (9.3) and 9B apply to these selections as well. To be explicit, use normalized arclength at $\beta P$ on each antipode-to-pilot branch, permit $t$ in (9.3) up to $\beta$ with $s\le\min(b_0,t)$, and in (9.4) restrict the label intervals to $(\alpha,\min(b_0,t))$. Both branch lengths at $\beta P$ are at least a fixed positive multiple of $P$ by the translated-grid separation in (9.4). For the diagonal differentiation take $s+\delta<b_0$. Use a joint subsequence with the generic choices. Uniqueness of fast trajectories in 9B gives exactly the same $Z(t,s)$ at almost every common $s$, including its label derivative at density points.

## Size and direction of the gap

Fix a typical special $s$ satisfying all those conclusions, the maximal estimates, and the Lebesgue point property for $w=u_0(s)$. In physical units denote the chord between the two selections by $D$ (a vector here). We claim
$$
 |D(\beta P)|/P=P^{-1/2+o(1)},\qquad
 \liminf_P\frac{|\det(D(\beta P),\partial_s Z_s)|}
 {|D(\beta P)|\,|\partial_s Z_s|}>0 . \tag{29.3}
$$
The constants in this assertion need not be uniform in $s$.

We have $e_*(Ps)\to w$ by the quiet-window average and (9.7) on intervals of length $h/P$ in scaled time. On each fixed physical interval of length $h_0$ after $Ps$, $u$ converges in $L^1$ to $w$ by the same maximal estimate. Initial positions range over a compact set with transverse coordinates bounded away from zero in opposite signs. Compare to $v=1$ straight motion with Harry velocity $w$ and these initial data. Continuous dependence gives an $o(1)$ error for each fixed $h_0$ since ranges stay away from zero. In coordinates along $w$ and perpendicular to it, write $(x,y)=X$. Then $q=(\rho+x)/2$ is constant, with $q$ and $\rho(0)-q$ bounded below by positive constants where time zero here denotes launch. Also
$$
 \rho'=2-2q/\rho,\quad x=2q-\rho,\quad y=\pm2\sqrt{q(\rho-q)} .
$$
Thus at $h_0$ the range is $2h_0+O(\log h_0)$ uniformly as $h_0\to\infty$, since it first grows at least linearly. The longitudinal component $D_x$ is $O(\log h_0)$ and $|D_y|\ge c_1\sqrt{h_0}$ for a constant $c_1>0$. Hence $D_y^2-D_x^2\ge c_2 h_0$ for fixed large $h_0$ and large indices.

Given an arbitrarily small tolerance, first enlarge $h_0$, then take $\delta>0$ small with $s+\delta<b_0$. By the bootstrap in [9C](09c-line.md), both vectors $X(Ps+\ell)/(2\ell)$ are within the tolerance of $-w$ for $h_0\le\ell\le\delta P$. Indeed the initial relative errors can be made arbitrarily small by the preceding estimates, and the mean error of $u$ on every such initial segment can be made arbitrarily small by (9.7). The integral inequality with coefficient $.6$ there applies unchanged.

On this interval the exact chord equation is
$$
 D'=a(I-nn^\top)D,\qquad
 a=\frac{2v}{\rho_1+\rho_2},\qquad
 n=\frac{e_1+e_2}{|e_1+e_2|}.
$$
Project $X_1-X_2$ perpendicular to $e_1+e_2$ to verify it. As $n_x^2\ge n_y^2$, differentiation gives
$$
 (D_y^2-D_x^2)'\ge a(D_y^2-D_x^2)
$$
with difference $a(n_x^2-n_y^2)|D|^2$. See also [Cone.algebra](lean/Snitch/Cone.lean). Since $\rho_i\le B_P+\ell_0+2\ell$, integration gives $D_y^2-D_x^2\ge c_3 P^v\ge c_4 P$ at $\ell=\delta P$ for positive constants depending on the fixed choices. Conversely $\rho_i\ge(2-\epsilon)\ell$ with arbitrarily small $\epsilon>0$ gives $|D|\le C P^{1/(2-\epsilon)}$ there by Gronwall. Up to $\beta P$ the ranges then stay at least $\delta P$ by closing, so the remaining amplification is bounded. Taking successively smaller tolerances proves the size estimate.

At $s+\delta$ the common limiting bearing is arbitrarily close to $-w$ for small $\delta$ by the same bootstrap. The limiting tangent $\partial_s Z(s+\delta,s)$ is almost parallel to that bearing by the finite angular integral in 9B. Fix $\delta$ small enough that this tangent makes an angle bounded away from zero modulo $\pi$ with **all** chords satisfying $|D_y|\ge |D_x|$. On $[s+\delta,\beta]$ the scaled spatial derivative of the flow converges to an invertible matrix at the endpoint, uniformly for initial data approaching the common point. This follows from the variational equation on a positive range floor, continuous dependence in absolute positions, and uniform convergence of the scaled Harry paths. Apply the integral of the derivative along the shrinking starting chord. The limiting matrix also transports the tangent to $\partial_s Z_s$, so the angle stays bounded away from zero modulo $\pi$ at $\beta$. This proves (29.3).

Continue with [the common time of separation](29b-split.md).
