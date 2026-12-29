# Round 26E · Joining the prepared front to the stable sweep

**PROVED.** We now use the **actual** circle at target speed $V=1-1/p$. Put $L=\log p$, $n=Jp$ with a sufficiently large fixed positive integer $J$. We first hold $J$ fixed and take $p$ large. Tube-width constants below can be chosen independently of $J$. Size thresholds may depend on $J$. All uncomputed constants are absolute unless a dependence is indicated.

## 1. An exponentially accurate radial interval

Use the preliminary path in [round 22](22-upper.md) through the angular change, then [round 20B](20b-iteration.md) from the choice of tangent $-4/p$ through the two straight legs at the end, **before** its final sweep. Use $\Delta=1/L$, $B_0=\exp(L^{902})$ and
$$
 F=e^{200n}.
$$
The estimate (20.7) applies with this $F$. In its proof $\lambda_*^{-1}=e^{100J}\le p$ eventually, $\log F=O(p\log p)$ with a common implied constant eventually and $p^2/F$ is negligible. The estimate before inversion, the lower real-part derivative bound and the inverse disks in that proof can therefore all use constants independent of fixed $J$. We have a distance scale $R$ bounded by $\exp(O_J(p))$, in which the entire surviving front has relative coordinates
$$
 (x,Y(x)),\quad x\in I\subset[.7,1.1],\qquad
 |Y|\le e^{-190n}
$$
on the complex tube of radius $c/L$ about $I$, for an absolute $c>0$. We did not divide the coordinates in (20.7) by their real maximum here. The real interval is nondegenerate and we can include limiting endpoints as always. This prefix includes the exact first catch. Its cost is $\exp(O_J(p))$ by those same estimates.

Choose the new distance unit $R'=10^{10}R$. Wait for $R'/V$, adding 1 to the range in the new units. With $r=(x^2+Y^2)^{1/2}$ near $x$, the parabolic data of [part A](26a-control.md) are
$$
 q=(1+10^{-10} r)\frac{r+x}{2r},\qquad
 w_{\rm par}=\frac{Y}{r+x},\qquad
 B=w_{\rm par}\exp(w_{\rm par}^2/2).
$$
Thus $q=1+10^{-10}x+O(e^{-380n})$ in the same complex tube. On a half tube the derivative error is $O(L e^{-380n})$. The map is univalent there by integration on segments and its real image interval $I_q$ has inverse disks of radius $c_0/L$, with absolute $c_0>0$, by the same argument as in round 20. Decrease $c_0$ if necessary. On this tube $|q-1|\le 10^{-8}$ eventually and the incoming $B(q)$ is holomorphic with modulus $\le e^{-120n}$.

## 2. Synthesizing the incoming family of part B

For $|q-1|\le .1$ take $z=Z_p(q)$ from [part B](26b-reference.md), and let $w_1,y_1$ be its reference data at $s=1$. Define
$$
 W(q)=\frac{y_1}{2q},\qquad
 B_f(q)=W(q)e^{W(q)^2/2},\qquad
 G(q)=e^{-T_0/q} B_f(q),\qquad T_0=p^{1/2}.
$$
These formulas use the axes of part A, so the desired vector is $(-w_1,y_1)$. Here $|z-1/4|\le .09$, $|W|\le C p^{.175}$ by (26.4), and $\operatorname{Re}(1/q)\ge .8$. Thus $G$ is real on real points, holomorphic and bounded by $.05$ on that whole fixed disk for all large $p$. In particular **only the discounted function** is required in the steering lemma. The log-coordinate continuation in part B supplies its fixed domain even when $\lambda$ has made many complex turns.

In units $R'$ and time units $R'/V$ apply part A with $G,n$, and continue the last straight velocity $(1,0)$ for $T_0$ more such time units. On real data (26.3) holds for every finite real $w_{\rm par}$, and $w\mapsto w e^{w^2/2}$ increases strictly from $-\infty$ to $\infty$. Thus $q$ is constant during this continuation, the range is positive, and the new $B$ is exactly the value at time $100n$ multiplied by $e^{T_0/q_{\rm out}}$. With the small error in $q_{\rm out}$ in (26.2), we obtain
$$
 |q_{\rm out}-q|\le e^{-160n},\qquad |B_{\rm new}-B_f(q)|\le e^{-4n}
$$
on the $c_0/L$ tube, by the displayed holomorphic exponential formula. In particular the error $e^{-5n}$ has been multiplied by at most $e^{2\sqrt p}$, and the error in the exponent is $O(\sqrt p\,e^{-160n})$ with $|B_f|\le e^{C p^{.35}}$.

Shrink $c_0$ by a constant factor so $\lambda=\exp(LZ_p(q))$ has $|\arg\lambda|\le .01$ on this tube, on the sheet real over $I_q$. This follows from the derivative bound on $Z_p$. By (26.4), $|W|\to\infty$ there, with $\operatorname{Re} W^2\ge |W|^2/2$. Thus the inverse $w_{\rm par}$ near $W$ exists and is holomorphic with $|w_{\rm par}-W|\le e^{-3n}$. For example set $w_{\rm par}=W+\epsilon$ and solve
$$
 \log(1+\epsilon/W)+W\epsilon+\epsilon^2/2
       =\log(1+(B_{\rm new}-B_f)/B_f)
$$
on $|\epsilon|\le e^{-3n}$, isolating $W\epsilon$ and contracting. The root agrees with the physical real inverse by strict monotonicity. This supplies analytic data at the end of the run. We do not require the inverse for complex data on the whole long real-time segment. Restoring the longitudinal axis of part B, the actual relative coordinates differ from $(w_1,y_1)$ by at most $e^{-2.9n}$ on the smaller tube, by the polynomial formulas in part A. Reflection of the longitudinal coordinate here is simply a choice of axes for the next leg.

## 3. An interval of logarithmic length comparable to $\log p$

On real $q\in I_q$ we have $|Z_p(q)-1/4|<.0001$ eventually by (26.5). In particular the real $\lambda$ interval $I_\lambda=[l,r]$ satisfies
$$
 p^{.2499}\le l\le r\le p^{.2501}.
$$
The variable change in the complex direction is essential. Around each $\lambda_0\in I_\lambda$ use $|\lambda-\lambda_0|\le c_1\lambda_0$, where $c_1>0$ is sufficiently small and fixed. Then the branch $z=\log\lambda/L$ real at the center differs from its center value by at most $2c_1/L$. Composing with $Q_p$ gives $q$ in the previous tube, by the bounded derivative in (26.5). The formulas just obtained give the holomorphic data with the same error on these relative disks. Local choices agree by the real-axis branch. There is no sum of errors over the length of the interval.

Run the reference control of part B from $s=1$ to $s=p a_0$, with $a_0=p^{.249}$ and $b_0=p^{.251}$ as in [part C](26c-stability.md). Use distance and time units **both** $R'$ again, so Harry moves at unit speed and the target at $V$. The origin of the longitudinal axes for Harry is chosen to put the current Harry position at $(1,0)$ in the reference frame. We verify the following properties throughout the relative disks, shrinking $c_1$ if needed:
$$
 w_{\rm ref}(s)=\lambda(1+o(1)),\quad |y_{\rm ref}(s)|\le C|\lambda|^{1-m},
 \qquad |(w,y)_{\rm true}-(w,y)_{\rm ref}|\le e^{-2.5n}.
 \tag{26.20}
$$
Here the subscript “true” on the real interval means the actual transported front. For each fixed real $s$ in this interval use a straight complex segment from $p\lambda$ down to $s$. Parametrize that segment by $s'=s+\xi(p\lambda-s)$, $0\le\xi\le1$, and write $d=\lambda-s/p$. Since $s/p\le a_0=o(|\lambda|)$, $d/\lambda=1+o(1)$. We have $|s'|\ge c(s+\xi p|\lambda|)$, with an absolute $c>0$, by the small sector. The last half $\xi\ge1/2$ is treated by (26.7), with $|h|\le C(p|\lambda|)^{-m}$, giving $w=d(1-\xi)(1+O(1/|\lambda|))$.

On the first half, while $|w/d-(1-\xi)|\le.1$, the equation $dM/d\xi=(p d/w)(M-h(s'))$ has $\operatorname{Re}(d/w)\ge1/2$, $|d/w|\le3$. Backward integration bounds $|M|\le C(s+\xi p|\lambda|)^{-m}$ by monotonicity of the majorant, just as in (26.8). The integral of $p|B|$ in $\xi$ is therefore $O(L/|\lambda|)$, closing the estimate for $w/d$. At $\xi\le1/p$ there is also the stronger estimate $|M|\le C|\lambda|^{-m}$. Indeed the endpoint at $1/p$ has this bound, and the additional forcing costs at most
$$
 C\int_0^{1/p}p(s+\eta p|\lambda|)^{-m}\,d\eta\le C|\lambda|^{-m}
$$
since $m<1/2$. These estimates give (26.20) for the reference. The formulas are holomorphic on each relative disk. At real parameters they give the same hit solution as in part B, by uniqueness near contact in (26.7) and then ordinary uniqueness. Hence at $s=1$ they agree with (26.4) on the disks by the identity theorem. They solve (26.6) as $s$ varies by analytic continuation of its integral equation from real parameters, using continuous dependence and the uniform bounds just proved.

For the true-data comparison the reference is at relative distance comparable to $|\lambda|$ from the singularity and in a small complex sector, with $|y/w|=o(1)$. On a small fixed relative ball about it the right side of the $(w,y)$ equations in (26.6) is holomorphic with derivative bounded by $C/|\lambda|$, by the explicit normalization formula and the bounded clock factor. Analytic dependence and Gronwall give amplification at most
$$
 \exp(C p a_0/|\lambda|)=e^{o(p)} ,
$$
which closes (26.20) by continuity and prevents contact on the real segment. This also shows why using the target-speed normalization outside the pulse stage without changing the clock would be inappropriate.

## 4. The initial error for the exact sweep

At $s=pa_0$ let $x=a_0+w$. In the reference this is $x_{\rm ref}(\lambda)=\lambda+O(D)$ by step 1 of part C, $D=b_0/a_0$. The same holds for the true map by (26.20), on all the relative disks of the preceding step. The reference graph at $a_0$ evaluated at the reference argument gives the reference height by (26.7) for real parameters and then by analyticity. By Cauchy on half disks both $x$ derivatives are $1+o(1)$ uniformly. Thus the real true range of the horizontal label coordinate is an interval $[u,v_1]\subset[2a_0,b_0/2]$ eventually and each real center $x$ in it has an inverse disk of radius $c_2x$ by integration on segments and the argument principle. Use a smaller absolute $c_2>0$ when necessary. Branches agree by real monotonicity. The true height, as a function of $x$, differs from the reference graph by a holomorphic function $\psi$ of modulus at most $e^{-2n}$ on these disks. Indeed use (26.20) and compare the reference heights at the two $x$ arguments at the same $\lambda$. The reference derivative is at most polynomial there by its larger-domain bound. A common translation of the two heights by Harry's transverse coordinate leaves the difference unchanged.

Extend $\psi$ as a real $C^{p+1}$ perturbation $\varphi$ on the full initial interval of part C. Use two separate real cutoffs equal to 1 on the actual interval and zero below $(1-c_3)u$ and above $(1+c_3)v_1$ respectively, with $0<c_3<c_2/10$ fixed. For instance convolve the indicator of the half-line starting at $(1-c_3/2)u$ with $p+3$ uniform probability densities on $[-c_3u/(2(p+3)),c_3u/(2(p+3))]$. Use the reflected construction at the other end. Multiply their product by the local continuation of $\psi$, using zero off the support. The $j$-th derivatives of the cutoffs in their transition intervals are bounded by $(Cp/x)^j$ for $j\le p+1$, by differentiating distinct convolution factors as in round 18A. At every point of the support a disk of radius $c_4 x$ for a fixed $c_4>0$ is available for the original function. Cauchy and Leibniz therefore give
$$
 |\varphi^{(j)}(x)|\le e^{-2n}(Cp/x)^j,\qquad 0\le j\le p+1 .
$$
Differentiating $(x-a_0)^{p-1}\varphi$ $p$ and $p+1$ times, using $0\le x-a_0\le x$, gives respective bounds $e^{-2n}(Cp)^p/x$ and $e^{-2n}(Cp)^{p+1}/x^2$ after increasing $C$. Division by $p!\ge(p/e)^p$ yields
$$
 \|D_{a_0}\varphi\|_\infty+\operatorname{Lip}D_{a_0}\varphi
 \le e^{-2n} C_5^p . \tag{26.21}
$$
Here $C_5$ does not depend on the fixed integer $J$. Choose $J$ sufficiently large that (26.10) holds. Apply [part C](26c-stability.md) and [part D](26d-nonlinear.md) to this **actual** graph with the real extension. No approximation is made in the assignment of any label to its point of the perturbed graph.

The last path is specified by the characteristic iteration, based only on computed initial data. The total cost is accounted for in [the main report](26-upper.md).
