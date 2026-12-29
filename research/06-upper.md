# Round 6 · Matching the small-speed coefficient

**PROVED.** With $G_{\rm Cat}=-\int_0^{\pi/4}\log(\tan x)\,dx$,
$$
 \boxed{\quad T(v)/d=1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)
       \qquad(v\downarrow0).\quad} \tag{6.1}
$$
The lower estimate is [round 1, part 2](01b-slow.md). This round proves the matching upper estimate. It gives no numerical speed threshold and no explicit bound on the little-oh error. All constants in the qualitative uniform estimates here and in the two continuations are uncomputed. They are independent of sufficiently small positive $v$. The coefficient is approximately $19.23023$ (NUMERICAL). No matching high-speed exponent is inferred.

| Range | Lower | Upper | Status |
|---|---|---|---|
| Circle, $0<v<1$ | $\max(W,D_3,D_R)$ | $U_2$ | PROVED, quoted growth inputs |
| Circle, $0<v\le0.0058$ | same | $U_s$, also $10.13$ below or at $0.00006$ | QUOTED upper inputs |
| Circle, $v\downarrow0$ | (6.1) | (6.1) | PROVED matching constant and slope |
| Circle, $v\uparrow1$ | $\liminf(1-v)^2T/d\ge 2b(1)/(1+\log(b(1)/c(1)))$ | $\log(T/d)\le2p\log p+O(p)$ | PROVED |
| Straight-start class | also $10^{-5}(1-v)^{-2}\log(1/(1-v))$ | see [round 5](05-lower.md) | PROVED conditional on this prefix |

All finite bounds in the table are in units of $d$.

## HEURISTIC selection and tests

1. A second landing after the analytic first one removes the factor $p^p$ (20%). Angular stretching by coasting could spread the far-end layer. An unavoidable amplification of transverse errors before the turn would defeat it. This targets C1.
2. A tangency maneuver with overrun $v^4$ costs $o(v)$ and yields uniformly Hölder continuous unit tangents after landing (70%). A rapidly turning corner at the first hit is the main test. This would make the repository's tangency idea asymptotically efficient.
3. A direct ordered sweep exists on a uniformly regular open arc for sufficiently small $v$, with speed density within $O(v)$ of its initial value (85%). The singular field loses one derivative, but the integral in the chase parameter should gain it back. A nonintegrable diagonal term would refute the method.
4. The tail adjacent to the opening survives the initial quarter lap with uniform Hölder control (65%). This requires a common tangent at both ends. An initial angular mismatch can produce uncontrolled stretching near the other end. The last three results together would match the small-speed slope.

**Decision.** I could not justify the proposed second landing. In the small-angle regime a straight chase reducing the forward range by a factor $\delta$ amplifies an infinitesimal transverse displacement by $\delta^{-v/(1-v)}$, obtained by integrating $v/\rho$ on the axial solution. Thus simply advancing to distance $1/p$ can consume a factor of order $p^{p-1}$ at the rounded speed. I pursued the remaining three conjectures. The construction uses two straight legs as in [paper/sec6.tex, design T](../paper/sec6.tex), with a vanishing overrun and actual trajectories. The sweep proof below uses a direct integral equation. No estimates for a regularized family are assumed.

## PROVED · A short tangency maneuver

Take $d=1$. Write $P=1/(1-v)$, $n=(1+v)/(1-v)$ and $\Delta=v^4$. Run horizontally right at speed one up to $t_1=P+\Delta$. This catches the label at angle zero at time $P$ and no other. Positions in this section are relative to Harry. Include the limiting point of the two ends in the first-stop front as an auxiliary point. The hit label itself is never required to continue.

### First-stop geometry

For a starting angle $\alpha$ put $u=\sin^2(\alpha/2)$ and let $(x,y)$ be the position at $t_1$, $\rho=\sqrt{x^2+y^2}$. By the straight flow in [round 2](02-upper.md),
$$
 x+v\rho=-(1-v^2)\Delta-2u,\qquad
 (1-u)^n u=(|y|/2)^{2n} A^{1-n},\quad A=(\rho-x)/2 . \tag{6.2}
$$
Indeed $\sigma^{2n}\eta^2$ is constant with the nonnegative real square-root coordinate $\sigma$, and $\eta^2=A$, $\sigma^2=y^2/(4A)$. The first identity is the integral of $(x+v\rho)'=-(1-v^2)$. In particular $x<0$. At $\alpha\to0$ on either side $A$ stays bounded and bounded below for fixed $v$, so $y\to0$ and $x\to-(1+v)\Delta$.

In a small fixed neighborhood of this auxiliary point the front is a graph $x=X(y)$. The following estimates hold there for all sufficiently small $v$. We use $C,c>0$ which may change between inequalities.
$$
 |X'|\le C(v+|y|),\qquad
 c |y|^{2n-2}\le -X''(y)\le C(1+v/(\Delta+|y|))
       \quad (y\ne0). \tag{6.3}
$$
Here are details, including uniformity. On the relevant branch $u$ is small, and the second equation in (6.2) defines $u$ as a function of $x,y$ by the small inverse of $b\mapsto (1-b)^n b$. Its first derivative is bounded below by $1/2$ and its second derivative is bounded and nonpositive for small $b$, uniformly for $1\le n\le5/4$. With $x<0$ we have $A\ge\rho/2\ge |y|/2$. Partial derivatives of its right side in (6.2) through orders $j=0,1,2$ are $O(|y|^{n+1-j})$, by $|\nabla A|\le1$, $|D^2 A|\le C/\rho$ and the power rule. The same holds for $u$, and $u_x\ge0$ because $A_x\le0$. At $y=0$ near the actual point $A>0$ the equations are $C^2$ for each $v>0$. The derivative in $x$ of the first implicit equation is $\ge1-v$, so the solution is unique on this branch and has the stated slope and upper absolute second derivative by implicit differentiation, since $\rho\ge c(\Delta+|y|)$. To see the chart covers a fixed interval, take the original angles from 0 to a small fixed positive angle and their negatives. By reflection and continuity they cover such an interval in $y$ (transverse distance never decreases on this straight run). Uniqueness of $x$ at each $y$ and noncontraction preclude a fold. Away from this angular neighborhood the first run converges in $C^2$ to the translated circle by smooth dependence off the axis of contact, since all such trajectories for $v=0$ stay uniformly separated over the run.

For the lower curvature estimate let $g(y)=(|y|/2)^{2n}A(X(y),y)^{1-n}$. Along the graph the preceding upper bounds give $|A'|\le C$, $|A''|\le C/\rho$ on a fixed small chart. Thus $(\log A)'=O(1/|y|)$, $(\log A)''=O(1/y^2)$ and
$$
 g''/g=\big[2n(2n-1)+O(n-1)\big]/y^2\ge 1/y^2
$$
for sufficiently small $v$. Since $A$ is bounded above this gives $g''\ge c |y|^{2n-2}$. The inverse used for $u$ is increasing and convex with derivative bounded below, so $d^2u(X(y),y)/dy^2\ge c|y|^{2n-2}$. Differentiating the first equation twice now gives the lower bound in (6.3), since the Hessian of the Euclidean norm is positive semidefinite off zero.

The slopes are uniformly Hölder with exponent $\beta=1/8$. Indeed integrating the upper bound in (6.3) over a distance $h$ gives at most $C(h+v\log(1+h/\Delta))$ (split at zero). Use $\log(1+x)\le C_\beta x^\beta$ and $v\Delta^{-\beta}\le1$. The global curve converges in position and oriented unit tangent to the translated circle, using (6.3) near zero, convergence away from it, and the speed bound for displacement. These statements concern arclength or the regular graph charts. A uniform derivative bound in the original angle at the removed label is unnecessary.

### Tangency and the second straight run

At $y_0>0$ solve $X(y_0)-y_0 X'(y_0)=0$. The left side starts at $-(1+v)\Delta$ and increases with derivative $-y X''(y)$. By (6.3) it increases by at least $c y^{2n}$ and at most $C(y^2+vy)$. Therefore the unique zero in the chart satisfies
$$
 c v^3\le y_0\le C v^{4/(2n)}\le C v^{3/2}.
$$
Here the lower bound follows by substituting a sufficiently small multiple of $v^3$ into the upper increment bound. Run along the ray to this point, at speed one, for time $P s_0$, where $s_0=|(X(y_0),y_0)|$ is comparable to $y_0$ by tangency. The time is $o(v)$. Use coordinates $(s,Y_0(s))$ in the frame with first axis the ray and second axis its counterclockwise normal. On a fixed smaller chart $ds/dy$ is between $1/2$ and 2. The tangent line is supporting and meets only this point, by (6.3) locally and convergence to the circle elsewhere. On the chart, with $\delta=|s-s_0|$,
$$
 c\delta^{5/2}\le Y_0(s)\le C\delta^{1+\beta},\qquad
 |Y_0'(s)|\le C\delta^\beta,\qquad |Y_0''(s)|\le C v^{-3}. \tag{6.4}
$$
For the lower bound use $Y_0''\ge c|y|^{1/2}$ by (6.3), the change of graph axis and $2n-2\le1/2$. In the tangent remainder integral over length $\delta$, on the middle half the linear weight is at least $\delta/4$. On a subinterval of length at least a fixed multiple of $\delta$ there $|y|\ge c\delta$ since $dy/ds\ge1/2$. This gives the lower bound, also when the interval crosses $y=0$. The upper bounds follow from the first chart estimates and the zero slope at tangency.

During the second run the transverse coordinate of every other point stays positive, so only the chosen label is hit, at the end. The limiting two ends at this new hit and the auxiliary point from the first hit are included when describing the geometrical curve. We will prove that the new curve is uniformly $C^{1,\alpha}$ in arclength, with a matched tangent at the seam, and compute its length in [part A](06a-landing.md). The [sweep and deadline](06b-sweep.md) then use only this regularity and closeness to a circle.
