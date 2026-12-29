# Round 1 continued · Lower derivative at the stationary problem

**PROVED.** With $G_{\rm Cat}=-\int_0^{\pi/4}\log(\tan x)\,dx$,
$$
 \liminf_{v\downarrow0}\frac{T(v)/d-(1+2\pi)}{v}
 \ \ge\ 3+4\pi+4G_{\rm Cat}.
$$
This is one-sided. In particular this argument does not assume the existence of a derivative.

**Proof.** Scale to $d=1$ and put $D=1+2\pi$. Take any sequence $v_i\downarrow0$ that realizes a finite lower limit, using paths within $v_i^2$ of the optimal times with deadlines $T_i$. If no such sequence exists the conclusion follows from the elementary lower bound $T(v)\ge D$. Then $T_i\to D$. Extend each path constantly to $D+1$ after discarding finitely many indices. Pass by Arzelà–Ascoli to a single uniform limit $H_0$. Since every target moves at most $v_i T_i$, the image of $[0,D]$ under $H_0$ contains the circle. Indeed for each label any limit point of its hit times is a visit to the initial point. This argument requires no simultaneous convergence of hit times.

A 1-Lipschitz path from the center covering the circle in time $D$ consists of the unit radial segment and one unit-speed lap. To see this, the first visit costs at least 1 and covering the circle after it costs at least $2\pi$ by length. Equality forces a straight first segment and precludes any nonempty open time interval off the circle after time 1, since the remaining time has to cover arclength $2\pi$. A continuous angle lift on the circle is absolutely continuous with speed at most 1 (use local angle charts). Its oscillation is at least $2\pi$ and its total variation at most $2\pi$. Equality forces monotonicity and speed 1. Rotate and reflect the coordinates for the limit and the whole sequence. Thus $H_0(t)=t$ up to time 1, then $H_0(1+b)=e^{ib}$ for $0\le b\le2\pi$ in complex notation.

For $0<\alpha<2\pi$ the only visit is at $1+\alpha$. On any compact time interval from zero ending earlier, the distance to $e^{i\alpha}$ stays positive. The trajectories converge uniformly to $e^{i\alpha}$ there by the speed bound and separation from $H_i$. The derivatives in the label converge uniformly to $i e^{i\alpha}$ by their variational equation in [part 1](01-lower.md), since its coefficient matrix is bounded by a constant times $v_i$ for this fixed interval and label. With the notation from that part, (1) and integration in time give
$$
 \frac{(1-v_i)T_i-D}{v_i}
 \ \ge\ \int_0^{2\pi}\int_0^{D+1}
  {\bf1}_{t<\tau_i(\alpha)}\frac{l_i\sin^2\chi_i}{\rho_i}\,dt\,d\alpha.
$$
Use zero extension at and beyond contact. The integrand is measurable by continuous dependence on the open survival set. Fatou's lemma on $t<1+\alpha$ gives the lower limit
$$
 I+\int_0^{2\pi}\int_0^\alpha \frac12\sin((\alpha-b)/2)\,db\,d\alpha
 =I+2\pi,
$$
where
$$
 I=\int_0^1\int_0^{2\pi}
 \frac{(1-t\cos\alpha)^2}{(1+t^2-2t\cos\alpha)^{3/2}}\,d\alpha\,dt.
$$
Indeed the chord on the circle has length $2\sin((\alpha-b)/2)$ and its angle with the tangent has this half-difference as a representative modulo sign and $\pi$. On the straight segment the radial projection of the relative vector is $1-t\cos\alpha$.

Here are the integration details. For $t<1$, $e=(e^{i\alpha}-t)/|e^{i\alpha}-t|$. The integrand in $I$ is $\partial_\alpha e\cdot i e^{i\alpha}$. Integrating by parts on the whole circle converts it to $(1-t\cos\alpha)/|e^{i\alpha}-t|$. This is bounded by 1. With $c=\cos\alpha$ and $R=|e^{i\alpha}-t|$, write the latter expression as $-c\,\partial_tR+(1-c^2)/R$. Integration from 0 to 1 gives
$$
 c(1-2\sin(\alpha/2))+(1-c^2)\log(1+1/\sin(\alpha/2))
$$
for almost all $\alpha$ (use the primitive $\log(t-c+R)$). The first term integrates to $8/3$. For $x=\alpha/2$ the second integral is $\int_0^\pi (1-\cos 4x)\log((1+\sin x)/\sin x)\,dx$. Its unweighted part is $4G_{\rm Cat}$ since $1+\sin x=2\cos^2(x/2-\pi/4)$, $\int_0^\pi\log\sin x\,dx=-\pi\log 2$ and $\int_0^{\pi/4}\log\cos x\,dx=-(\pi/4)\log2+G_{\rm Cat}/2$. The first standard integral follows by averaging the sine and cosine integrals on the first quadrant and using the double-angle identity. The second follows by adding and subtracting the log-sine and log-cosine integrals on the eighth circle and applying that same identity. The cosine-weighted part, by integration by parts with vanishing endpoint terms, is
$$
 \tfrac14\int_0^\pi\frac{\sin(4x)\cos x}{\sin x(1+\sin x)}\,dx
 =\int_0^\pi (1-\sin x)(1-2\sin^2 x)\,dx=\tfrac23 .
$$
So $I=2+4G_{\rm Cat}$. Adding back $\lim T_i=D$ proves the claim. The scale is restored by dividing times by $d$.

**Hostile check.** The limit path was selected once for the whole circle. The exceptional join point has measure zero. The argument discards a nonnegative contribution at the singular end of every trajectory. Thus it gives no matching upper estimate. No differentiability of $H_i$ beyond the speed constraint is assumed. The case of a positive gap above $D$ in the stationary limit needs no regular perturbation theory.

## HEURISTIC ranking after round 1

| Rank | Statement | Chance | Test and gain |
|---|---|---:|---|
| 1 | A numerical all-speed deadline at most the one in L5 | 95% | The explicit graph construction is promising. A failed complex inverse or lost derivative would invalidate that proof. Replaces unquantified finiteness. |
| 2 | C1, $T/d\le \exp(C/(1-v))$ for one absolute $C$ | 60% | Monomials have only exponential transform cost. Singularities near a landing endpoint may still cost $p^p$. A superexponential necessary time would refute it. |
| 3 | C4 for every fixed finite $N$ with a uniform constant depending only on $N$ | 70% | Finite point control by shear and transversality is plausible. Configurations degenerating with $v$ test uniformity. Would isolate continuum effects. |
| 4 | C3 for every path | 50% | Misalignment is expensive after a cut. An $o((1-v)^{-3})$ construction kills it. |
| 5 | The slow-speed lower coefficient is attained | 65% | A regularized first-hit sweep might converge with integrable stretch. A positive first-order cost in the closing layer would raise the slope. |

**Missing lemma and next step.** For C1 we need to bound the transformed data after the geometric prefix, including the noncircular radius error. Controlling the transform on a single monomial cannot do this. Next I examine the actual circle, the landing map, and the transformed equation. The start-of-round upper bounds and new lower bounds are in the [round table](01-lower.md).
