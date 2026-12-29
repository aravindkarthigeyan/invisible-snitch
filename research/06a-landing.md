# Round 6 · Uniform regularity and length at the start of the sweep

**PROVED, continued from [the tangency maneuver](06-upper.md).** We work in the heading coordinates of the second straight run. Keep $\beta=1/8$, $\delta=|s-s_0|$, and (6.4). In this part $s$ is the initial longitudinal coordinate, not yet arclength.

## Straight transport estimates

Write $F(X)=X/|X|$ for nonzero vectors, $\Phi_t(X)$ for the flow of $v F(X)-(1,0)$, and $J_t$ for its position derivative. In a time interval of bounded length with bounded positions the following estimates hold if the initial transverse coordinate $y$ is positive and small:
$$
 \int\frac{dt}{|\Phi_t(X)|}\le C\log(C/y),\qquad
 \|J_t\|\le (C/y)^{Cv},\quad \|J_t-I\|\le C v\log(C/y)(C/y)^{Cv}. \tag{6.5}
$$
Indeed the transverse coordinate is nondecreasing and the first coordinate decreases with speed at least $1-v\ge1/2$. Integrate $(x^2+y^2)^{-1/2}$ in that coordinate. The derivative equation has coefficient $v\,DF$ with norm $v/|\Phi_t|$, giving both derivative bounds. The same estimates hold for negative transverse coordinates using their modulus. For the second run (6.4) allows $(C/y)^{Cv}\le C\delta^{-Cv}$ with a new absolute constant. The second derivative of the flow is bounded by $C\delta^{-6}$ there for small enough $v$, from variation of constants with source $vD^2 F[J_t,J_t]$, $|D^2 F|\le C/y^2$ and the same exponential bound on all subintervals. Each fixed multiple of $v$ used as an exponent below is made small by reducing the speed threshold.

## Matched tangent after the second run

Denote the final point $\Phi_{P s_0}(s,Y_0(s))$ by $(X_f,Y_f)$ and the initial and final bearings by $e_i,e_f$. For $\delta>0$,
$$
 |Y_f|\le C\delta^{1+\beta-Cv},\qquad \rho_f\ge\delta .
$$
The first estimate follows by integrating $Y'=vY/\rho$ in time, the second by noncontraction against the point hit at that time. The final point tends to zero at the tangent label by the axial invariant
$$
 X_f+v\rho_f=s+v\rho_i-(1+v)s_0
$$
and the transverse estimate. To bound its derivative, use autonomy of the flow, which gives $J(v e_i-(1,0))=v e_f-(1,0)$ by differentiating time translation for each off-axis input. Consequently
$$
 |Y_f'(s)|\le C\Big(\|J\|\big(|Y_0'(s)|+vY_0/\rho_i\big)+v|Y_f|/\rho_f\Big)
 \le C\delta^{\beta/2}. \tag{6.6}
$$
For the last inequality, if $\delta<s_0/2$, $\rho_i\ge s_0/2>\delta$. Otherwise $s_0\ge c v^3$ gives $v\le C\delta^{1/3}$. Use (6.4)–(6.5) and take $Cv<\beta/2$. Differentiating the axial invariant gives
$$
 (1+v e_{f,x})X_f'=1+v\rho_i'-v e_{f,y}Y_f',
$$
so $1/2\le X_f'\le2$ for small $v$. Thus both sides form one graph through the origin with matching zero slope there. The longitudinal speed in the original parameter need not be continuous across the hit.

Here are details ensuring a **uniform** Hölder exponent for the slope $Q=Y_f'/X_f'$. Besides $|Q|\le C\delta^{\beta/2}$, we have
$$
 |Q'|\le C(v^{-3}\delta^{-Cv}+\delta^{-6}),\qquad
 |Q-Y_0'|\le C v\log(C/\delta)\delta^{-Cv}. \tag{6.7}
$$
These follow by differentiating the position composition twice using (6.4) and the second derivative estimate, and by comparing $J$ with $I$. For two inputs at distance $h<1$ put $\eta=h^{1/100}$. If either is within $\eta$ of $s_0$, both are within $2\eta$, so the difference is $O(h^{\beta/200})$. Otherwise the intervening interval stays at distance at least $\eta$. If $v\ge h^{1/8}$ use the first estimate in (6.7) times $h$, with $Cv\le1$. If $v<h^{1/8}$ use the second at the two points plus the uniform $\beta$-Hölder bound on $Y_0'$ from the first chart. Both give $O(h^{\beta/200})$ or better. Compact parts outside the smaller chart are uniformly smooth by separation and (6.5) or ordinary smooth dependence. Hence arclength parametrization has uniformly Hölder tangent of exponent
$$
 \alpha=\beta/200=1/1600
$$
including across the seam. Uniform comparison of the longitudinal and arclength metrics on the chart follows from the derivative bounds. Values and tangents converge to those of the unit circle by the local estimates and convergence away from the vanishing chart center. Noncontraction, the strictly increasing graph coordinate across the single hit and the first-stop embedded curve give an embedded closed curve with just the endpoints identified.

## Length and first variation

Let $U$ be its length, and let $I=2+4G_{\rm Cat}$ as evaluated in [round 1](01b-slow.md). We claim
$$
 U=2\pi+vI+o(v). \tag{6.8}
$$
On the first leg let $l(t,\theta)$ denote the norm of the derivative in the starting angle, initially one. For labels off the axis the variational formula of [round 1](01-lower.md) and (6.5) give
$$
 0\le (l(t_1,\theta)-1)/v\le C\log(C/|\sin\theta|)|\sin\theta|^{-Cv}
$$
with a uniformly integrable majorant by taking $Cv\le1/2$. For fixed such angle, the first variation tends to the integral from 0 to 1 of
$(1-t\cos\theta)^2/(1+t^2-2t\cos\theta)^{3/2}$ by smooth dependence and $t_1\to1$. This follows either from the derivative equation or the nonnegative length rate $v l\sin^2\chi/\rho$. Integrating over labels gives $I$. The two exceptional labels have zero measure, and the lengths are the integrals over the open arcs by continuity at the endpoints and monotone exhaustion.

The additional length divided by $v$ on the second leg tends to zero. On the local chart its density in $s$ is bounded by $C\log(C/\delta)\delta^{-1/2}$, again by (6.4)–(6.5) and bounded initial slope. This majorant is integrable uniformly near the moving center, by translating the variable to $s-s_0$. Outside any fixed small neighborhood the contribution tends to zero since the elapsed time tends to zero and the ranges are bounded below. This proves (6.8).

Reparametrize the curve by arclength $s\in[0,U]$, starting at the second hit and following the positive tangent around the circle. Write $X_0(s)$ for the absolute positions and $W_0=X_0'$ for the unit tangents. After identifying the intervals by linear scaling, $X_0,W_0$ converge uniformly to $e^{is}, i e^{is}$ on the limiting interval $[0,2\pi]$. One justification is convergence on compact arcs off the seam together with (6.8), the preceding local graph bounds, and convergence of the starting position and tangent. In particular the chord lower bound $|X_0(s)-X_0(t)|\ge c |s-t|$ holds whenever $|s-t|\le 3U/4$, by the Hölder estimate at short distances and the limiting circle at the remaining distances.

Continue to [the exact ordered sweep](06b-sweep.md).
