# Round 21 · Angular support estimates and a fixed-speed lower bound

**PROVED.** For every $0<v<1$ there is a strict improvement $D_{21}$ of the power-law lower bound from round 7, given in (21.2). At half speed a second estimate gives
$$
 \boxed{T(1/2)>36.66\,d.} \tag{21.1}
$$
The latter uses a finite integer and rational certificate for a supporting-function inequality. A trajectory discretization is not used.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$ | PROVED, QUOTED input G1 below |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED and certificates here and [round 16](16-upper.md) |
| $v\uparrow1$ | liminf of $(1-v)^2T/d$ above 15.71 | $(V/v)(C\log p\,\log\log p)^p$ | PROVED [round 19](19-lower.md), [round 20](20-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

## HEURISTIC selection and attempts to refute

1. The support of the target disk on the side facing Harry gives a strict improvement at every speed, 95%. The bound on the farthest range cannot be attained everywhere. A loss from vanishing support on the forward side would be the main obstacle. This strengthens round 7.
2. A family of angle-dependent supporting functions for $1/r$ gives $T(1/2)>36d$, 80%. Derivatives in the boundary normal can be integrated by parts. A flat facet of the hull or a large displacement in the opposite direction tests the inequality. This is the quantitative target.
3. Replacing the entire convex hull by a translated disk of the same perimeter gives a universal lower estimate on its instantaneous growth, 20%. A thin or asymmetric hull might grow more slowly, even though the initial hull is a disk. An extremal-shape theorem of this kind would simplify sharper bounds.
4. Coupling a better instantaneous estimate to the late reversal argument immediately raises the leading quadratic coefficient, 15%. The early perimeter estimate is strongest at times of order $d$. Its relative gain can be lost near $v=1$.

The first two approaches work with a moving supporting direction at each time, so turns, circles and pauses are included. Two or three labels lack the winding and support floor. At $v=0$ the support-growth term vanishes. At $v$ near one the fixed-speed calibration below is not substituted into the asymptotic proof. Cases with a line segment of maximizers are addressed by angular differentiation a.e.

## PROVED · A simple improvement over the full speed range

Use units $d=1$, $P=1/(1-v)$, $D=1+vt$, $m=1-(1-v)t$ for $0\le t<P$. Let $L$ be hull perimeter divided by $2\pi$, and use angular brackets for the mean over the unit normals $n$. Let $p_0=(S-H)\cdot n$ at a maximizer $S$ of $S\cdot n$, and $r=|S-H|$. **QUOTED** [record, Theorem G1, steps 1–4](../record/tex/sec_G.tex#L49), for the winding, support derivative and perimeter formula. They give $L=\langle p_0\rangle$, $L'=v\langle p_0/r\rangle$ a.e., taking the maximizer giving the right time derivative if needed. The entire disk of radius $m$ about Harry is in the hull. In fact there is a target on every bearing by winding, with range at least $m$ by closing, hence $p_0\ge m$ in every direction. All target positions satisfy $|S|\le D$.

Take $\theta$ to be the angle of $n$ from $H$ (arbitrary axis for $H=0$). For $\cos\theta\ge0$ the support maximizer has $S\cdot n\ge H\cdot n\ge0$. Thus $S\cdot H\ge-D|H||\sin\theta|$. In these directions
$$
 r^2\le D^2+t^2+2Dt|\sin\theta|,\quad
 \frac1r\ge\frac1{D+t}+\frac{Dt(1-|\sin\theta|)}{(D+t)^3}
$$
by the tangent inequality for the inverse square root. Elsewhere use $r\le D+t$. Set $I(t)=(1+(1+v)t)^{v/(1+v)}$. The resulting linear differential inequality integrates to
$$
 L(P^-)\ge L_{21}:=I(P)\left[1+
 \frac{v(\pi-2)}{2\pi}\int_0^P
 \frac{(1-(1-v)t)(1+vt)t}{I(t)(1+(1+v)t)^3}\,dt\right].
$$
With $c(v)$ the balanced affine minorant of [round 3](03-lower.md), (3.3) implies
$$
 \boxed{\quad T(v)/d\ge D_{21}(v)=\frac{1+2\pi c(v)L_{21}}{1-v}
 >D_{\rm pow}(v).\quad} \tag{21.2}
$$
Use the left limit if the first hit occurs at $P$, and the same inequality before it otherwise. The integral is strictly positive for every $v>0$.

## PROVED · A support inequality for stronger bounds

In what follows $p$ is a local support variable, unrelated to the integer used in the upper bounds. Normalize lengths at the observation time by $D=1+vt$. Write $z=|H|/D,\ \zeta=t/D$, $x=\cos\theta$, $p=p_0/D$, $R=r/D$, $\ell=L/D$. Then
$$
 0\le z\le\zeta\le1,\qquad 1-\zeta\le p\le P_x:=1-zx,\qquad \langle p\rangle=\ell .
$$
The support is Lipschitz in $\theta$. At every differentiability point its tangential component is $p_\theta$, by comparing the support against the same maximizing point under both positive and negative angular changes. This fixes the maximizer and justifies the formula for $L'$ without any regularity assumption on the hull boundary. In physical coordinates $S/D$ is the sum of $H/D$ and $pn+p_\theta n^\perp$. Consequently
$$
 R^2\le1-z^2-2z(xp-\sin\theta\,p_\theta).
$$

For any nonnegative differentiable trigonometric polynomial $h$ use $1/R\ge(3h-h^3 R^2)/2$. This follows from $(hR-1)^2(hR+2)\ge0$. Multiply by $p$, substitute the upper bound on $R^2$ and integrate by parts on the term $-z h^3\sin\theta\,p p_\theta$. There is no boundary term. Thus
$$
 \frac{L'}v\ \ge\ \langle A p+C p^2\rangle,\qquad
 A=\tfrac12(3h-(1-z^2)h^3),\qquad
 C=\tfrac32 z h^2(h\cos\theta+h'\sin\theta). \tag{21.3}
$$
For any nonnegative constant $\lambda$, with $m_0=1-\zeta$, it follows that
$$
 \frac{L'}v\ \ge\ \lambda\ell+
 \left\langle\min_{m_0\le u\le P_x}((A-\lambda)u+C u^2)\right\rangle . \tag{21.4}
$$
The independent lower estimate $L'/v\ge\ell/(1+z)$ always holds. We now give a finite certificate using (21.4).

## PROVED · Certificate at $v=1/2$

The entire certificate is [support21.py](certificates/support21.py). The steps below justify the extension over continuous angles, offsets and time. All displayed grid values used by the program are rounded by integer floors, with negative floors rounded toward minus infinity. The fixed scale for lower bounds is $10^{10}$.

**Offsets.** Divide $0\le z\le1$ into $N=1024$ equal intervals. On interval $j$ use
$$
 h=a+b\cos\theta+d_2\cos(2\theta)+e\cos(3\theta).
$$
The table S1 and function coeff in the certificate specify $a,b,d_2,e,\lambda$ by affine interpolation at the midpoint in the table, flooring each to thousandths. These five values are kept constant over the whole interval. Their selection is immaterial to validity. The checker verifies that the first four are nonnegative and at most $1.11,.84,.47,.22$, respectively, and $0\le\lambda\le3$. It checks $h\ge0$ by the four cubic Bernstein coefficients on each of $[-1,0],[0,1]$ in $x$. For an interval $[k,k+1]$ these are $h(k), h(k)+h_x(k)/3,h(k+1)-h_x(k+1)/3,h(k+1)$ where here $h$ is the polynomial in $x$. Nonnegative coefficients suffice by the binomial expansion in the nonnegative Bernstein basis.

**Every value of the support.** At a grid node consider $B(u)=a_1u+c_1u^2$, $a_1=A-\lambda,\ c_1=C$. We produce $v_0+s_0m_0$ below $B$ for all $m_0\le u\le P_x$, $s_0\ge0$. Put $r_0=\max(0,1-(j+1)/N-1/128)$.
* If $c_1\ge0$ and $a_1+2c_1r_0\ge0$, use the tangent at $r_0$ evaluated at $m_0$.
* If $c_1<0$ and $a_1+c_1P_x>0$, use the chord from 0 to $P_x$ evaluated at $m_0$.
* In the remaining cases use the minimum over $[0,P_x]$, at the vertex for $c_1>0$ and $2c_1r_0<-a_1<2c_1P_x$, otherwise at $P_x$. This includes a constant polynomial.

For interpolation one must keep the support interval nonempty at every endpoint. On time interval $i$ the checker therefore uses the common lower floor $\bar m=1-(i+1)/N$ throughout, and only $j\le i$. Hence $P_x\ge\bar m$ at every interpolated node, even with the rounded $x$. All occurrences of $m_0$ for the finite bound may thus use $\bar m$.

**Angular and offset interpolation.** Fix $0\le t_0\le1$ and take $u=\bar m+(P_x-\bar m)t_0$. The expression $(A-\lambda)u+C u^2$ is a smooth function of $z,\theta$ with this fixed scalar parameter. The nodal affine lower bounds just obtained hold for every such $t_0$. The following absolute bounds hold for its second derivatives:
$$
 |\partial_{\theta\theta}|\le8000,\qquad |\partial_{zz}|\le2000.
$$
Here are details. The absolute trigonometric coefficient sums of $h,h',h'',h'''$ are bounded by $2.7,2.5,4.8,11$, using complex Fourier series. For $K=h\cos\theta+h'\sin\theta$, the corresponding first three are bounded by $5.2,12.5,35.6$ by the product rule. For $C$ this gives $57,243,1200$, and for $A-\lambda$ it gives $17,32,111$. The coefficient sums for $u,u',u''$ are bounded by $2,1,1$. Hence the second derivative is bounded by
$222+64+17+4800+1944+342<8000$. As a polynomial in $z$ it has degree at most 3 with sum of absolute coefficient bounds at most $2(3+3(2.7)/2+2.7^3)+4(57)<300$. Thus its second $z$ derivative is bounded by 1800.

Use $n=1792$ angle intervals on $[0,\pi]$ by evenness and periodicity. The program evaluates $x$ to within $2\cdot10^{-12}$ by the Taylor polynomial of cosine through degree 29, with the argument error below $10^{-15}$, then rounding toward zero and clamping to $[-1,1]$. The rational bounds on $\pi$ use Machin's identity and alternating series. The expression at fixed $z,t_0$ is an even trigonometric polynomial of degree at most 12, with coefficient sum at most 300. Its derivative in $x$ has norm at most $300\cdot12^2$ by $|T_j'(x)|\le j^2$ for the Chebyshev polynomials, directly from $|\sin(j\theta)|\le j|\sin\theta|$. The resulting error is less than $10^{-6}$.

Linearly interpolate the bounds between angular endpoints and between the two offset endpoints, for each fixed $t_0$. A twice differentiable function on a segment of length $d_0$ with second derivative bounded by $M_0$ differs from its linear interpolant by at most $M_0 t(d_0-t)/2$ at distance $t$ from the left endpoint, by the two quadratic comparison functions. Thus its mean error is at most $M_0d_0^2/12$ and pointwise error at most $M_0d_0^2/8$. The interpolated lower bound no longer depends on $t_0$, so the function $p$ can now be arbitrary within the stated bounds. Average the angle interpolation by trapezoid weights, keep the worse of the two offset endpoint estimates, and subtract
$$
 \frac{8000\cdot10}{12n^2}+\frac{2000}{8N^2}+10^{-6},
$$
using $\pi^2<10$. This is a bound on the full mean in (21.4), including the minimization. The code implements it in slope_bound. In the integer expressions the denominators for $x,h,K$ are $W,W^3\cdot1000,W^4\cdot1000$, respectively, $W=10^{12}$. The common denominator of $A-\lambda,C$ is $2(1000W^3)^3 W N^2$. The additional two powers of $NW$ in denom are for the quadratic in $u$.

**Time.** Take cuts $\zeta=i/N$ so $t_i=2i/(2N-i)$, $D(t_i)=2N/(2N-i)$. Start with $V_0=1$ as a lower bound for $L(0)$. On the whole next interval
$$
 \ell\ge V_i(2N-i-1)/(2N)
$$
by monotonicity of perimeter. For each $j\le i$, take the certified right side of (21.4), and its maximum with the elementary estimate $\ell/(1+(j+1)/N)$. Take the minimum over $j$ and the offset endpoints. This gives $s_i\le L'/v$ throughout the time interval a.e. The extra maximum with the elementary estimate at $(i+1)/N$ is harmless. Update with a downward rounding
$$
 V_{i+1}= V_i+s_i\,\frac{2N}{(2N-i)(2N-i-1)} .
$$
This integrates a lower bound over an entire time interval and never uses an approximate solution of an ODE. The checker gives $V_N=17641864130/10^{10}$.

**Chronological factor.** For a rational point $x=299/625$ write $s=\sqrt{1-x^2}$, $f$ as in round 3, $k=f(x)s/(2-xs)$. The tangent minorant on $[0,1]$ and concavity on $[-1,0]$ show that
$$
 f(q)\ge a-k q,\qquad a=\min(f(x)+x k,e^{\pi/\sqrt{15}}-k)>1.5638,\quad 0<k<1 .
$$
For the rational check use
$$
 f(x)=\sqrt{1-xs/2}\exp\left(
 \frac{\pi/2-\arctan(\sqrt{15}x/(4s-x))+\arctan(1/\sqrt{15})}{\sqrt{15}}\right)
$$
from the integral in round 3. The square roots are bracketed by integer squares, the arctangents by alternating sums through powers 41 and 43, and the exponentials on $[0,1]$ by the sum through degree 15 with remainder bounded by $2/16!$. The crossing proof (3.3) only uses the affine minorant and $k\le a$, so it applies with this $a$. Finally $T(1/2)/d\ge 2+4\pi aV_N>36.66$ as asserted.

## Referee checks and ranking

* **Abandoned**, replacing the hull by a disk of equal perimeter. Such a replacement does not follow from containment in the outer disk, and the instantaneous support velocity depends on the tangential component.
* **Abandoned**, using a single worst-case disk point for all normals. At any fixed positive time strictly before the first possible hit there is a positive support floor, and part of the angular integral necessarily has strictly smaller range.
* The half-speed calculation involves finite rational arithmetic, not a Lean proof of the certificate. The clipping floor and the lower bound on $\ell$ have to hold on the **entire** time bin. In particular setting $1-z$ as a lower bound on $p$ at an unknown actual displacement $z<\zeta$ would be unjustified.
* The leading coefficient at high speeds in round 19 has not been increased by this early estimate.

**HEURISTIC ranking.**

1. C1, $\log(T/d)\le CP$, 65%. The spiral amplifies logarithmic width. The outstanding issue is the preliminary angular transition. A lower bound above every such exponential would refute it.
2. A superquadratic universal lower bound, 70%. The scaled time needed for a separation may depend on position across a continuum. A uniformly quadratic construction would refute it.
3. An upper below $10^4d$ at half speed, 60%. A shorter turn sequence and a less restrictive real slope test could suffice. A stronger fixed-speed lower would refute it.
4. C3, $T/d\ge cP^3$, 40%. The structure beyond bounded budgets remains poorly controlled. A subcubic upper would refute it.
5. C2, $\log(T/d)=\Theta(P)$, 30%. A polynomial construction or a necessary superexponential scale would refute it.

**Most important missing lemma.** Obtain a fixed analytic width in the normalized input of the spiral construction. The next round tests the complex geometry of the first contact and the option to modify the opening.
