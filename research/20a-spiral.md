# Round 20A · An autonomous spiral that expands differences of logarithms

**PROVED.** There are fixed constants $U\in(0,1)$, $\omega>0$, two radii $r_-<r_+$, two bearings $\theta_-<\theta_+$ and positive rates $a,b$ with
$$
 \gamma=b/a>1
$$
having the passage property proved below. These are constants of one physical spiral, independent of $p$. Constants in the analytic estimates and all smallness thresholds are absolute and not computed.

## The control and the phase plane

Normalize the target speed to $V=1-1/p$ as before. Starting a new leg at clock zero, set $D=D_0+Vt,\ \tau=\log(D/D_0)$ and prescribe
$$
 H'=VU\mathcal R_{\omega\tau} e_1.
$$
Here $\mathcal R$ denotes rotation and $e_1=(1,0)$ in freely chosen orthonormal axes. The angle of these axes relative to the physical plane is fixed at the start of the leg. We allow either orientation. For the relative vector $(S-H)/D$ use polar coordinates $(r,\theta)$ in the frame rotated further by $\omega\tau$. In the $\tau$ clock the exact ODE is
$$
 r'=1-r-U\cos\theta,\qquad
 \theta'=U\sin\theta/r-\omega . \tag{20.2}
$$
This follows by projection and $D'=V$ in physical time. It holds throughout the leg for all actual positive ranges because Harry's speed is below the target speed. In particular a real run of logarithmic duration $T$ costs $(D_0/V)(e^T-1)$.

For a fixed sufficiently small $\delta>0$ choose
$$
 \omega=1-\delta,\qquad d_*=\tfrac38\delta^2,\qquad
 U^2=\frac{\omega^2+d_*^2}{1+\omega^2},\qquad
 r_\pm=\frac{1\pm d_*}{1+\omega^2}.
$$
The equilibria have $U\cos\theta_\pm=1-r_\pm$ and $U\sin\theta_\pm=\omega r_\pm$ in the first quadrant. Both tend to the same equilibrium as $\delta\to0$, but the small parameter will be fixed once for the whole construction.

Put $D_*=r_+-r_-$, $x=(r-r_-)/D_*$, $y=r'/(\delta D_*)$ and use scaled time $s=\delta\tau$ for this phase-plane argument. This is a regular chart near the segment between the equilibria since $U\sin\theta$ is bounded away from zero. With $z=r'$ in the old clock, write
$$
 \sigma(r,z)=\sqrt{U^2-(1-r-z)^2},\qquad
 r''=J(r,z)=-z+\sigma(\sigma/r-\omega).
$$
The limiting vector field in the new variables on a neighborhood of $[0,1]^2$ is
$$
 \frac{dx}{ds}=y,\qquad
 \frac{dy}{ds}=\frac{J(r_-+D_*x,\delta D_*y)}{\delta^2D_*}
             =\tfrac34x(1-x)-2y+O(\delta). \tag{20.3}
$$
The error includes first derivatives and is holomorphic on a fixed complex neighborhood. In fact
$$
 J(r,0)=\frac{\sigma(r,0)(1+\omega^2)}{r(\sigma(r,0)+\omega r)}(r-r_-)(r_+-r),
 \qquad J_z(r_\pm,0)=1/r_\pm-2 .
$$
The prefactor tends to 2 and $D_*/\delta^2\to3/8$. On the whole chart $J_z(r,0)=-2\delta+O(\delta^2)$ by the formula at $r_-$ and the bounded derivatives before rescaling. The second-order remainder in $z$ after rescaling is $O(D_*)$. This proves (20.3) and also shows the error is $O(\delta)(x(1-x)+|y|)$ on the real unit square.

At $(0,0)$ the positive eigenvalue in scaled time tends to $\sqrt{7/4}-1$. The other is negative. At $(1,0)$ the two eigenvalues tend to $-1/2,-3/2$. Thus for small fixed $\delta$, in the original logarithmic clock the saddle has eigenvalues $a,-a_2$ and the sink has $-b,-b_2$, where
$$
 a,a_2>0,\quad 0<b<\delta<b_2,\qquad
 \gamma=b/a\longrightarrow \frac{1/2}{\sqrt{7/4}-1}>1 .
$$
In particular we may impose $\gamma>1.4$ and $b_2>1.2\delta$.

The wedge $0<x<1,\ 0<y<1-x$ carries the positive unstable branch of the saddle to the sink. On $y=0,\ 0<x<1$ the second derivative in (20.3) is strictly positive by $J(r,0)$. On $y=1-x$ the derivative of $x+y$ is at most
$$
 (1-x)(3x/4-1+O(\delta))<0
$$
by the factored error estimate. The branch starts inside since its unstable tangent has positive slope. It stays in the wedge by the boundary inequalities, monotonicity of $x$ and uniqueness at the equilibrium. Along it $x$ increases to a limit and $y\to0$, because $y$ is nonnegative, integrable and has bounded derivative. A limit below 1 would make $dy/ds$ eventually positive bounded away from 0, which is impossible. This also proves convergence without appealing to the general theory of plane limit sets.

For a definite choice of $\delta$ one can take the first $2^{-k}$ for $k\ge4$ with $0<r_-<r_+<1$, $\sigma$ positive on the wedge closure, the above strict eigenvalue conditions, and $(d/ds)(x+y)<0$ all along $y=1-x,\ 0\le x<1$. Also impose $a/\delta<1$, which holds eventually. Existence follows from the estimates. These are tests of explicit functions and do not use the positions of any unknown target.

## PROVED · Uniform complex passage estimate

Here and below $O(\cdot)$ is uniform with $\delta$ fixed. Use a complex input number $w$ with $\operatorname{Re} w$ large and $|\operatorname{Im} w|\le\operatorname{Re} w$. Assume
$$
 \theta=\theta_-+2\arctan(e^{-w}),\qquad |r-r_-|\le e^{-2\operatorname{Re} w}.
$$
Prescribe a positive real logarithmic duration $T$, with
$$
 bT-\gamma\operatorname{Re} w\ \ge\ \operatorname{Re} w/10
 \quad\text{or, more generally,}\quad
 bT-\gamma\operatorname{Re} w\ge d_0\operatorname{Re}w
$$
for any fixed $d_0>0$. Use any sector of the inputs for which the latter inequality holds, with constants allowed to depend on $d_0$. There are real constants $k_0$ and $c_0>0$ independent of $T,w$ such that the outgoing tangent toward smaller angles from $\theta_+$ has a logarithm with
$$
 w_{\rm out}=-\log\tan((\theta_+-\theta_{\rm out})/2)
      =bT-\gamma w+k_0+O(e^{-c_0\operatorname{Re} w}),\qquad
 |r_{\rm out}-r_+|=O(e^{-c_0\operatorname{Re} w}). \tag{20.4}
$$
The formulas describe the actual real output, with positive real tangent, and functions holomorphic in any analytic input family satisfying the estimates on an open domain. The logarithm is the continuation of the real one. In particular no choice of the principal logarithm of a rapidly rotating complex tangent is made.

### Exiting the saddle

In linear eigenvector coordinates $(z_1,z_2)$ near $(0,0)$ use eigenvectors $(1,a/\delta)$ and $(1,-a_2/\delta)$ in $(x,y)$. The field in logarithmic time is $\operatorname{diag}(a,-a_2)z+N(z)$, $N=O(|z|^2)$ analytic. The input satisfies
$$
 z_1=C_-e^{-w}+O(e^{-2\operatorname{Re}w}),\qquad z_2=O(e^{-\operatorname{Re}w}),\qquad C_->0 ,
$$
since a positive angle increment at fixed $r_-$ increases $y$ to first order. More explicitly $C_-=2U\sin\theta_-/(D_*(a+a_2))$.

We detail the unstable branch used above. For small complex $\zeta$ it has a parametrization $\phi(\zeta)=(\zeta,0)+O(\zeta^2)$ such that the flow carries it to $\phi(e^{at}\zeta)$ as long as the latter parameter remains in the small disc along the time path. To see this solve
$$
 a\zeta\phi'=\operatorname{diag}(a,-a_2)\phi+N(\phi).
$$
For the terms of degree $n\ge2$ the diagonal inverses are $1/(a(n-1)),1/(an+a_2)$. In the sum of absolute Taylor coefficients weighted by the disc radius to their degree, they are bounded by $1/a$. Substitution of $(\zeta,0)$ plus an unknown series starting at degree two into $N$ has norm $O(R^2)$ and Lipschitz constant $O(R)$ on a ball of radius $R$ in this norm, by absolute convergence of the power series on a larger disc. For small $R$ the inverse followed by this substitution in the fixed-point equation is a contraction on that ball. This gives the convergent series and the invariance by differentiation.

Choose a fixed small positive $\zeta_0$. Evolve for complex time
$$
 T_1=(w+\log(\zeta_0/C_-))/a
$$
along the straight segment from 0. Its arclength element is at most 3 times the increment of the real part for large $\operatorname{Re}w$. Write $A=e^{-\operatorname{Re}w}$ and use $t$ for the real part of complex time in the estimates. The linear growth and the quadratic remainder give $|z|\le C A e^{at}$ by variation of constants. Indeed under twice the linear bound the relative error is at most $C A\int_0^t e^{au}du\le C\zeta_0$, so the bound closes by taking $\zeta_0$ small. The comparison orbit $\phi(C_-e^{-w}e^{a\tau})$ obeys the same bound and ends at $\phi(\zeta_0)$.

For the difference of the two orbits, put $E(t)=e^{-at}|\text{difference}|$. By the different initial bounds on the unstable and stable coordinates,
$$
 E(t)\le C(A^2+A e^{-(a+a_2)t})
            +C\int_0^t A e^{au} E(u)\,du .
$$
The integral of the coefficient is bounded. In the integral version of Gronwall the contribution from the inhomogeneous term under the integral is $O(A^2)$, using $\int_0^\infty e^{-a_2u}du<\infty$. Thus the exit state is $\phi(\zeta_0)+O(A)$ uniformly. All these solutions are holomorphic in the inputs by using a fixed segment parameter in $[0,1]$ and analytic dependence of the nonsingular ODE. For real inputs, all pieces use real time.

### Crossing the wedge and approaching the sink

Choose a fixed finite time $T_2$ carrying $\phi(\zeta_0)$ into a sufficiently small neighborhood of the sink, using the wedge proof. Dependence on the exit point for this fixed time is analytic with bounded derivative by compactness of the orbit segment. The entry point into the sink neighborhood thus differs by $O(A)$ from a fixed real point. At the sink take the basis $(1,b/\delta),(1,b_2/\delta)$ in coordinates $(1-x,y)$, and write the new components $Z_1,Z_2$. If $d_2=1-x$ at the fixed real point, its slow component is
$$
 Z_1=\frac{(b_2/\delta)(1-x)-y}{(b_2-b)/\delta}\ \ge\ c d_2>0
$$
by the wedge, and $|Z|\le C d_2$ there. Take $T_2$ large enough that $d_2$ is a sufficiently small fixed positive number.

The remaining time $T_3=T-T_1-T_2$ has real part at least $c\operatorname{Re}w$ and lies in a fixed acute sector about the positive real axis for large $\operatorname{Re}w$, by the duration condition. In this sector the field $Z'=\operatorname{diag}(-b,-b_2)Z+O(|Z|^2)$ has an analytic solution satisfying
$$
 |Z(\tau)|\le C d_2 e^{-b\operatorname{Re}\tau}
$$
for the initial points in question. The proof along every radial segment is the same quadratic bootstrap as at the saddle, now using the finite integral of $e^{-b\operatorname{Re}\tau}|d\tau|$. Holomorphy follows by the fixed segment parameter, also in the complex terminal time. For clarity, the segment solution as a function of terminal time satisfies the ODE by uniqueness along each ray and holomorphy.

The product $e^{b\tau}Z_1(\tau)$ has a common limit on this sector with error $O(d_2^2 e^{-b\operatorname{Re}\tau})$. Indeed its derivative is bounded in modulus by $C d_2^2 e^{-b\operatorname{Re}\tau}$. Integrate first along a ray to infinity. The limits for different rays agree by the same estimate on circular arcs in the sector. This limit is holomorphic in the starting point by locally uniform convergence, and differs from the starting $Z_1$ by $O(d_2^2)$. Thus it is a positive constant at the model point, with perturbation $O(A)$ at the actual entry. Also $e^{b\tau}Z_2(\tau)=O(e^{-c\operatorname{Re}\tau})$ for some $c>0$ by variation of constants and $b_2>b$. A polynomial factor in the equal-rate convolution case can be absorbed by reducing $c$.

From $U\cos\theta=1-r-r'$ the outgoing tangent has linear coefficient
$$
 \frac{D_*(1-b)}{2U\sin\theta_+}>0
$$
on the first sink coordinate. Here $b<\delta<1$. Consequently the tangent equals $e^{-b T_3}(C_++O(e^{-c_0\operatorname{Re}w}))$ with a fixed $C_+>0$. Taking the logarithm of the factor near $C_+$ and keeping the exponential's exponent gives (20.4), with
$$
 k_0=-\gamma\log(\zeta_0/C_-)-bT_2-\log C_+ .
$$
For the radius the stated bound follows directly. This proof does not assert that the complex solutions can pass through the transition in real time. Complex time is legitimate here because the normalized field is exactly autonomous. Continue to [part B](20b-iteration.md).
