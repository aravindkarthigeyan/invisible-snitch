# Round 30C · Exact polynomial sweeps on the real front

**PROVED.** These results concern subsets of the circle. They demonstrate that an exponentially small angular interval can cause a long, curved pursuit front and still admit an **exact** polynomial time sweep. They do not imply the same conclusion for the full circle.

Use $p=\lceil1/(1-v)\rceil$, $V=1-1/p$ and initially $d=1$. Every path below uses target speed $V$, and is dilated by $V/v$ in time, with distance and time both multiplied by $d$ at the end. The thresholds in $p$ are uncomputed.

## An actual parabolic arm with a large empty initial interval

Let $T_0=p^{60}$. Run right at speed $V$ for time $T_0/V$. No hit is possible. Change axes so $X$ is the horizontal distance **to the left** from Harry and keep the sign of the vertical coordinate. The following whole subset can now be caught by one path in additional time $4pT_0$ for sufficiently large $p$:
$$
 Y>0,\qquad 1/p\le X/(2T_0)\le1-1/p . \tag{30.7}
$$
Reflection gives the analogous result for the other sign, as a separate choice of path. The selection uses the complete known front after the run. In particular all points in the material arc (30.7) are covered by a single path.

To prove it let $q$ be the initial squared cosine of half the angle from the rightward axis. During the initial run $(r-X)/2=q$ is constant and the other parabolic coordinate is $X+q$, initially $1-q$. Equation (2.2) of [round 2](02-upper.md) gives
$$
 1-q=(X+q)\exp\left(2-\frac{2T_0-X+1}{q}\right),\qquad
 Y=2\sqrt{q(X+q)} .
$$
Indeed $2T_0=q\log((X+q)/(1-q))+X+2q-1$. In the specified range there is exactly one $0<q<1$ for each $X$. The left side strictly decreases, while the right increases from zero and is positive at $q=1$. The root is continuous and strictly decreasing in $X$. Conversely the resulting coordinates are reached at the stated time since $X+q>1-q$ and the integrated equation gives the unique positive time to this state.

Write $x=X/(2T_0)$, $a=1/p$, $b=1-1/p$. On each complex disk of radius $x/(10p)$ about one of these positive real $x$, the fixed point equation for $q$ obtained by subtracting the right hand side from 1 is a contraction on $|q-1|\le e^{-T_0/p}$. In fact $\operatorname{Re}(2T_0-X+1)\ge1.8T_0/p$ and division by $q$ changes the exponent by $O(T_0 e^{-T_0/p})$. The right side and its $q$ derivative are bounded by $C T_0^2 e^{-1.7T_0/p}$. The fixed points agree on overlaps by uniqueness and are the real roots on the interval. In units of $2T_0$ the height is
$$
 f(x)=T_0^{-1}\sqrt{q(2T_0 x+q)}
 =\underbrace{T_0^{-1}\sqrt{2T_0 x+1}}_{f_1(x)}+f_2(x).
$$
The roots are taken positive on the real interval. The error on the above disks has modulus at most $e^{-T_0/(2p)}$ by the lower bound on the real part of $x$ and the fixed point estimate. The leading profile $f_1$ is holomorphic on the right half-plane. On $\mathcal U_{1/p}(a,b)$ its modulus is at most $2\sqrt{p/T_0}$, and one can use $3\sqrt{p/T_0}$ on a neighborhood. Apply (30.4) and (30.6) of [part B](30b-domain.md). The transformed field has $C^3$ norm bounded by
$$
 C p^{27}\sqrt{p/T_0}
 +C p^{26}(C p)^{p+3}\exp(-T_0/(2p))=o(1).
$$
Use the exact sweep in [round 28A](28a-uniform.md), giving (30.7). In particular the moment extension handles the square root without replacing the true graph by a parabola. The additional time is at most $2p$ in the new units. The waiting and shooting procedures of the full-circle exponential bound are not required for this result.

This portion spans $2T_0(1-2/p)$ longitudinally. Its material length at that time is at least this large and at most $2T_0+O(\sqrt{T_0})$, since $q$ decreases, $X+q$ is increasing there for large $p$ by the derivative bound above, and the variation of $2\sqrt q\sqrt{X+q}$ is $O(\sqrt{T_0})$. Yet its angular measure at time zero is $O(\sqrt{T_0}e^{-T_0/p})$, using $1-q\le (2T_0+1)e^{2-2T_0/p}$ and $1-q=\sin^2(\alpha/2)$. This example isolates the issue in the proposed cancellation from the question.

## A near-complete wing at a genuine first hit

There is also a construction from a first contact with **no empty interval**. Let $r\ge p$ be integral, $W=1-1/r$, $n=2r-1$. In the target-$V$ problem take the first run to the right at Harry speed $V/W$, for time $Wr/V$. This is admissible because $V\le W$ and gives exactly the first-stop front of [round 2](02-upper.md) with order $r$, by rescaling time. The forward label is hit. Rotate the axes to put the limiting upper bearing along the positive horizontal axis. In units of $2r$ the parametrization near this end of the arc is
$$
 \begin{split}
 t&=(1-2r z^n)^{1/2}/\sqrt n,\qquad
 \theta=2(\arctan t-\arctan(1/\sqrt n)),\\
 R(z)&=z\,\frac{1-z^n}{1-2r z^n+n z^{n+1}},\qquad
 (x,y)=R(z)(\cos\theta,\sin\theta).
 \end{split} \tag{30.8}
$$
For every fixed $0<c<2/\sqrt{27}$ with $r=p$, the full subarc $0<z\le c$ is exactly catchable in additional time $(2c+o(1))p^2$ in these original distance units. More generally, take $r=p^2$. Then one can catch $0<z\le 1-4\log p/p$ in additional time at most $4pr$ for large $p$. The fraction of the upper arm length covered tends to 1 in the latter case.

Here are the estimates. In a disk $|z|\le d_1<1$ with $r^4 d_1^{n-2}\to0$, (30.8) gives
$$
 |x-z|\le Cr |z|^{n+1},\quad |x'-1|\le Cr^2 |z|^n,\quad
 |y|\le C\sqrt r\, |z|^{n+1}.
$$
The denominators are within $O(r|z|^n)$ of 1 and the difference in the arctangent arguments is at most $C\sqrt r |z|^n$ by rationalizing the square root. Differentiating costs at most $C n/|z|$ in these estimates, with continuous limits at zero. Thus the horizontal coordinate is univalent, its image includes $|x|\le d_1-Cr d_1^{n+1}$ by the boundary bound, and on this image disk the graph has
$$
 |f(x)|\le C\sqrt r |x|^{2r}
$$
because $|z/x|\le1+O(r d_1^n)$ and $r^2d_1^n\to0$. For $0<d_2<1$ use (30.5) with $|z|=d_2$ and $k=p+j$, $0\le j\le3$. On any $0\le x\le b$ with $b/(1-d_2)$ inside this image disk, it gives
$$
 |h^{(j)}(x)|\le C p^j \sqrt r\,
       d_2^{-p-j}(1-d_2)^{-2r} x^{2r-1-j} . \tag{30.9}
$$
This includes zero by continuity for large $p$.

For $r=p$ choose $d_2=1/3$ and fixed $c<b<2/\sqrt{27}$, $3b/2<d_1<1$. Equation (30.9) has exponential factor $(27b^2/4)^p$ and polynomial prefactors. For $r=p^2$ choose $d_2=1/p$, $b=1-3\log p/p$ and $d_1=1-\log p/p$. Then $b/(1-d_2)$ is below $d_1$ with margin at least $(\log p)/(2p)$ eventually. Also $d_2^{-p}(1-d_2)^{-2r} b^{2r}\le\exp(-5p\log p+4p)$, so again the first three derivative bounds vanish. In each case (30.8) places the required interval within $[0,b]$.

Use $i=h$ on $[0,b]$, and the cubic Taylor continuation of $h$ from $b$ through 2. Reconstruct the height as in part A. This agrees with the actual graph up to $b$, since $x^{p-1}f(x)$ has zero derivatives through order $p-1$ at 0. The extension is $C^{p+3}$, including at 0 by the analytic input. Round 28A gives the $4pr$ allowance. In the first case use its estimates with the norm bound $m\to0$ chosen above twice the vanishing input norm. The drift is $O(m^2)$ and the physical clock factor is $p(1+O(m^2))$. For the requested labels the maximum horizontal gap is $c+o(1)$. Stop at their last hit, or use the supremum of the hit times, so the sharper allowance follows. The length fraction assertion follows from $R(z)=z(1+o(1))$ on the second required interval and the whole arm length $2r(1+o(1))$ by [round 13A](13a-cancellation.md).

The paths just proved are predetermined for all specified labels. They leave other labels unaccounted for, possibly at larger distances, and do not furnish a full-circle polynomial upper bound.

## Sharp threshold for this specific input transform

**PROVED.** For $r=p$ and each fixed $0<x<2/3$ in the horizontal chart,
$$
 \lim_{p\to\infty}|D_0 f(x)|^{1/p}=\frac{27x^2}{4}.
$$
Thus the preceding fixed-order ratio $2/\sqrt{27}$ is the threshold for exponential growth in the **unmodified** input transform. It gives no lower bound on all ways to sweep or otherwise catch an arm.

Indeed on every fixed disk $|x|\le d<1$ the expansion of (30.8) is
$$
 f(x)=-\sqrt n\,x^{2p}+O(p^4 |x|^{4p-1}).
$$
The first angle coefficient is $-2p n/(\sqrt n(n+1))=-\sqrt n$ and the angle remainder is bounded by $Cp^2|z|^{2n}$ by Taylor expansion of the square root and arctangent. Replacing $z$ by $x$ in the leading power costs a relative $O(p^2 |x|^n)$ by the inverse estimate just proved on a slightly larger disk. The radius multiplier also differs from $z$ by $O(p|z|^{n+1})$, which gives the stated bound. Choose $3x/2<d<1$ and apply (30.5) on the circle of radius $1/3$. The error in $D_0 f(x)$ is at most $Cp^4 3^p (3x/2)^{4p-1}/x$. The leading contribution is $-\sqrt n\binom{3p-1}{p} x^{2p-1}$ by [round 4](04-upper.md). The binomial is between $(2/3)(27/4)^p/(3p+1)$ and $(2/3)(27/4)^p$ by the largest-mass argument there. The ratio of the error bound to the leading term is at most a fixed polynomial in $p$ times $(3x/2)^{2p-1}$, tending to zero. This proves the claim.
