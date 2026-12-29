# Round 6 · Direct exact sweep and the first-order deadline

**PROVED, continued from [the landing](06a-landing.md).** Write $F(x)=x/|x|$ and $\mu=v/(1-v)$. All bounds in this part are uniform for small enough $v$, without a computed threshold. We use the label $s$ of the landed curve and a continuous pursuit parameter $a$ measuring progress in these labels. The physical clock is reconstructed explicitly.

## An open-arc lemma

Let $X_0$ be a regular parametrization on $[0,B]$ with $B\le 10$, tangent vector $W_0=X_0'$ bounded in $C^\alpha$, $0<\alpha<1$, and every chord of norm at least $c$ times the parameter difference for some $c>0$. Harry starts at $X_0(0)$. For sufficiently small $v$ depending only on these bounds, the following construction catches every point in order. It allows $|W_0|$ different from 1.

On $0\le a\le s\le B$ put
$$
 R(a,s)=\int_a^s W(a,x)\,dx,\quad
 M(a,s)=R(a,s)/(s-a),\quad E(a,s)=F(M(a,s)).
$$
Use the continuous diagonal value $M(a,a)=W(a,a)$. Determine $W$ by
$$
 W(a,s)=W_0(s)+\mu\int_0^a |W(t,t)|\,\partial_s E(t,s)\,dt,\qquad
 \partial_s E=\frac{DF(M)(W-M)}{s-t}\quad(t<s). \tag{6.9}
$$
In particular the apparent singularity uses a *difference* of tangents.

### Convergence of the iteration

Here are the function-space details. Let $\gamma=\alpha/2$, $\sigma=\alpha-\gamma$. Use the space of continuous vector fields on the closed triangle with finite norm
$$
 \|W\|=\sup|W|+\sup_{a\le s<s+h\le B}
 \frac{(s+h-a)^\sigma |W(a,s+h)-W(a,s)|}{h^\alpha}.
$$
This is complete by taking uniform limits of Cauchy sequences and passing the difference inequalities to the limit. On the closed ball of radius $c/4$ about the time-independent field $W_0$, all $|M|$ are at least $3c/4$, and all norms are bounded by a constant depending only on the lemma data. For two fields in the ball the segment between their averages also stays this far from zero. We claim that the integral operator on the right without the initial term and factor $\mu$ is uniformly bounded and Lipschitz in this norm.

Indeed with $r=s-t>0$, the average $M=\int_0^1 W(t,t+ur)\,du$ satisfies the same spatial difference bound up to a fixed constant by integrating $u^{\alpha-\sigma}$. In particular $|W-M|\le C r^\gamma$. Denote the integrand in (6.9) by $J(t,s)$. Then
$$
 |J(t,s)|\le C r^{\gamma-1},\qquad
 |J(t,s+h)-J(t,s)|\le C h^\alpha r^{-1-\sigma}\quad(0<h\le r). \tag{6.10}
$$
For the second inequality use the bounds on $W,M$ in the displayed expression for $\partial_s E$ and $|1/r-1/(r+h)|\le h/r^2$. The resulting denominator term is controlled since $h r^{\gamma-2}\le h^\alpha r^{-1-\sigma}$. The same inequalities for the difference of the two integrands hold with the extra factor $\|W_1-W_2\|$. To see the product estimate explicitly, differentiate along the segment in the ball. The derivative of $DF(M)(W-M)$ has terms $D^2F(M)[\dot M,W-M]$ and $DF(M)(\dot W-\dot M)$. Both have the same size and difference estimates as the undifferentiated numerator times $\|\dot W\|$, by bounded derivatives through order three. For spatial comparisons of derivatives of $F$ at two averages one can use a short segment when their separation is $<c/4$, and boundedness divided by $c/4$ otherwise. The diagonal factor $|W(t,t)|$ is bounded away from zero and independent of $s$.

Now integrate in $t$. When $s-a\ge h$ the second inequality gives $C h^\alpha(s-a)^{-\sigma}$, within a fixed factor of the desired bound. Otherwise split at $r=h$. The first bound on the portion $r<h$ costs $C h^\gamma$, and the second on the rest costs the same, which suffices when $s+h-a<2h$. The integral is continuous up to the diagonal by the first bound (the increment in $a$ at fixed $s$ is $O(|\Delta a|^\gamma)$). These calculations prove the claim. Multiplication by $\mu$ gives a contraction into the ball for small enough $v$. Starting from $W_0$ and iterating (6.9) thus specifies $W$, with $\|W-W_0\|\le C\mu$. It is jointly Hölder of exponent $\gamma$, in particular on the diagonal by comparing through a common upper value of $s$.

### Reconstruction

Set
$$
 H(a)=X_0(0)+(1+\mu)\int_0^a W(t,t)\,dt,\qquad
 \mathcal T(a)=(1+\mu)\int_0^a |W(t,t)|\,dt,\qquad
 S(a,s)=H(a)+R(a,s).
$$
Harry has physical speed one. For $a<s$, differentiation gives
$$
 R_a=-W(a,a)+\mu |W(a,a)|(E(a,s)-E(a,a)),\qquad
 S_a=\mu |W(a,a)| E(a,s).
$$
For example the first identity follows by integrating (6.9) from $a$ to $s$ and using Fubini, giving
$R(a,s)=\int_a^s W_0+\mu\int_0^a |W(t,t)|(E(t,s)-E(t,a))\,dt$.
The lower-end derivative uses (6.10), integrable with locally uniformly vanishing integral on shrinking terminal strips. Equivalently apply the fundamental theorem of calculus to $E(t,\cdot)$ and interchange the integrals. This justifies the formula even with Hölder rather than smooth data. Thus in physical time $dS/d\mathcal T=vF(R)$ until contact. The strict chord estimate $|R|\ge (3c/4)(s-a)$ and continuity through $a=s$ give exactly the required first hits. These formulas also identify the true trajectories by uniqueness off zero. The point at the initial endpoint is included at time zero.

## Two overlapping arcs of the landed circle

Use the landed $W_0$ and $U$ of [part A](06a-landing.md). Apply the lemma on $[0,3U/4]$ but execute only through $a_0=U/4$. Evolve the remaining points naturally under this same path. We next justify a uniform Hölder bound on the remaining front at $a_0$, despite the initial coincidence at the two ends of the original curve. Write $V(a)=W(a,a)$ for the diagonal of the first solution and $T_0=W_0(0)=W_0(U)$ for the common tangent. For points in the tail $s\ge U/2$ put $z=U-s$. Until contact,
$$
 R_a=-(1+\mu)V+\mu |V| F(R),\qquad
 W_a=\mu |V|DF(R)W,\qquad W=\partial_s R. \tag{6.11}
$$
These equations already hold on the overlap by construction. We use them first for $z>0$. The endpoint $z=0$ is an auxiliary copy of a label already caught.

For $a,z$ small we have $-T_0\cdot R\ge c(z+a)$ by initial regularity and (6.11), since $V=T_0+O(a^\gamma)$ and $\mu$ is small. Away from this corner the limiting stationary chord is bounded below on the remaining compact tail region, since $a\le U/4$, $s\ge U/2$. This follows uniformly from $H(a)=X_0(a)+O(v)$ and the bound on target speed, so there is no premature hit. These lower bounds extend up to the whole first stage by continuation.

Let $D$ denote orthogonal projection perpendicular to $T_0$. The transverse equation implies, near the corner,
$$
 |D R(a,s)|\le C(z+a)^{1+\gamma}
      +C\mu\int_0^a |D R(t,s)|/(z+t)\,dt .
$$
Divide by $(z+a)^{1+\gamma}$ and take a supremum through time $a$ for this fixed $z>0$. Since $\int_0^a(z+t)^\gamma dt\le(z+a)^{1+\gamma}/(1+\gamma)$, the supremum term is absorbed for small $\mu$. Thus $|F(R)+T_0|\le C(z+a)^\gamma$. Next $|DF(R)T_0|\le C(z+a)^{\gamma-1}$. The same argument with exponent $\gamma$ on $W-T_0$ gives
$$
 |W-T_0|\le C(z+a)^\gamma,\qquad
 |W_a|\le C\mu (z+a)^{\gamma-1},\qquad
 |\partial_s F(R)|\le C(z+a)^{\gamma-1}. \tag{6.12}
$$
On the remaining compact region all the estimates with enlarged constants follow by the range floor, bounded coefficients and the variational equation, continuing from the corner bounds or from initial data. In particular $W-W_0=O(\mu)$ uniformly, and (6.12) holds for the whole tail for $z>0$.

For clarity, take two tail labels with offsets $z$ and $z+h$ where $h>0$ is small. At times with $z+t\ge h$, write $D_W$ for the difference of their $W$ values. Then
$$
 |(D_W)_t|\le C\mu\big(|D_W|/(z+t)+h(z+t)^{\gamma-2}\big). \tag{6.13}
$$
Indeed $DF(R)=(I-F(R)F(R)^\top)/|R|$. The difference of the projections is at most $C h(z+t)^{\gamma-1}$ by (6.12). The difference of reciprocal ranges is at most $C h/(z+t)^2$ since $W$ stays bounded. Its multiplier, the projected tangent, is $O((z+t)^\gamma)$, also by (6.12). This proves (6.13). Start at time zero if $z\ge h$, and at $h$ otherwise. In the first case the initial difference is $O(h^\alpha)$, in the second $O(h^\gamma)$ by (6.12). The integral of the inhomogeneous bound from this start is $O(h^\gamma)$. Grönwall costs at most $(C/h)^{C\mu}$, so the difference at $a_0$ is $O(h^{\gamma/2})$ for all sufficiently small $v$. This proves a continuous Hölder extension of $W$ to the auxiliary endpoint. The positions extend there as well by bounded spatial derivative, with that one-sided derivative given by the extended $W$.

On $[a_0,U]$ the entire remaining front at $a_0$ thus has bounded $C^{1,\gamma/2}$ norm, by joining the overlapping estimates. Its chords are bounded below by $c$ times label distance by noncontraction from the landed data on intervals of length at most $3U/4$ (including the endpoints by limits). Apply the open-arc lemma again on this translated label interval. It gives a complete exact sweep from $a_0$ to $U$. The label $a_0$ was just caught. The artificial terminal endpoint need not actually be present. The common path is determined by the initial curve, the known speed and the two contractions. Segment velocities of Harry may have jumps. The target equation at each join before a hit follows from continuity of the field there, and no differentiability at a hit is required.

## PROVED · First variation of the deadline

Use $W(a,s)$ for the derivative in the initial arclength label at all surviving points across the two applications. It satisfies $W(a,s)=W_0(s)+O(v)$ uniformly. Let $l=|W|$, $e=F(R)$ and $T_s=W/|W|$ (the subscript here denotes the label). At $a<s$,
$$
 l_a=\mu |W(a,a)|\, l\,\frac{|(I-ee^\top)T_s|^2}{|R|}.
$$
In the two open-arc triangles the integrand after removing $\mu$ is bounded by $C(s-a)^{2\eta-1}$ with $\eta=\alpha/8>0$, by the spatial Hölder bounds and the chord floor. For the tail of the first stage (6.12) gives the bound $C(a+U-s)^{2\gamma-1}$. These are integrable and uniformly dominated after mapping both variables by the same linear factor $2\pi/U$ onto a fixed triangle. At points strictly inside the triangle the positions and derivatives tend to their stationary circle values, by the estimates above, the time bound $O(1)$ and the speed of the targets. For a unit circle the limiting integrand is $\tfrac12\sin((s-a)/2)$ in limiting labels. Integrate in $a$ up to each diagonal and use dominated convergence, recalling that $l(0,s)=1$. The diagonal values are continuous from within their respective triangles. The single artificial endpoint is irrelevant to the integral. We obtain
$$
 \int_0^U |W(s,s)|\,ds
 = U + v\int_0^{2\pi}\int_0^s \tfrac12\sin((s-a)/2)\,da\,ds+o(v)
 = U+2\pi v+o(v).
$$
The sweep clock multiplies this by $1/(1-v)$. Adding the two straight legs and using (6.8),
$$
 T(v)\le P+v^4+P s_0 + P\big(2\pi+vI+2\pi v+o(v)\big)
       =1+2\pi+(1+I+4\pi)v+o(v).
$$
With $I=2+4G_{\rm Cat}$ and the [lower estimate](01b-slow.md) this proves (6.1) after restoring $d$.

## What failed and what remains

**Abandoned.** Starting a direct sweep immediately at the first straight hit does not satisfy the matched tangent premise. The two limiting tangents have an angular mismatch, so the argument giving (6.12) cannot be used there. The tangency maneuver repairs this at a cost $o(v)$. Ordinary unweighted Hölder estimates in (6.9) also leave a logarithm in the spatial differences. The two exponents in the weighted space are important.

**HEURISTIC ranking.**

1. A superquadratic lower bound without a straight-prefix assumption, 55%. The analytic curve from round 5 is a serious restriction. A curved first approach admitting such a continuation would refute a naive extension.
2. C1, $T/d\le e^{C/(1-v)}$, 50%. The transformed monomial cost is favorable but the noncircular data remain the obstacle. A larger necessary log scale refutes it.
3. C3, $T/d\ge c(1-v)^{-3}$, 40%. Steering all labels may require a second macroscopic delay. A subcubic construction refutes it.
4. C2, $\log(T/d)=\Theta(1/(1-v))$, 25%. An analytic obstruction involving arbitrarily high orders could force it. Either subexponential growth or a superexponential obstruction refutes it.

**Most important missing lemma.** Replace the two explicit strands of round 5 by a local analytic obstruction that applies to every path. Next round returns to the large-speed lower bound.
