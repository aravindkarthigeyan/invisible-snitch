# Round 17 · A strict cost for reversing separated ranges

**PROVED.** The leading lower coefficient now satisfies
$$
 \boxed{\quad \liminf_{v\uparrow1}(1-v)^2T(v)/d
 \ \ge\ C_{17}=2B_1>15 .\quad} \tag{17.1}
$$
Here $B_1$ is the explicit one-dimensional minimum below. **NUMERICAL** evaluation gives $C_{17}\simeq15.26458$. The comparison with 15 uses finite rational inequalities, independent of that evaluation. The threshold speed for achieving a specified smaller coefficient is not computed.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ and the observation inequality below | $U_2$ | PROVED with QUOTED inputs of [round 7](07-lower.md) |
| $v\uparrow1$ | $(C_{17}-o(1))P^2$ | $(V/v)(Cp)^p$ | PROVED here and [round 14](14-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| $0<v\le1/2$ | first row | $140\,000/(2v)$ and the smaller quoted bounds of [baseline](00-baseline.md) where applicable | PROVED [round 16](16-upper.md) and QUOTED |
| $v=1/2$ | $D_{\rm pow}\simeq33.195803$ | $140\,000$ | PROVED, lower decimal NUMERICAL |

## HEURISTIC selection and tests

1. Retaining the radial arithmetic–geometric mean deficit improves the cost of every nonzero decrease in chronological order (90%). Infinitesimal pairs test uniformity. A gain depending on the range difference divided by the available time could survive even in a quadratic-time sequence.
2. The decrease from the maximum range to the subsequent minimum forces a nonlocal charge (80%). Many small oscillations might break up all large drops. Their cost before reaching the maximum is the main test. This could improve (15.1).
3. The resulting coefficient exceeds 15 (70%). Splitting the decreases between the two sides of the maximum is an adversarial test. An interior minimum below 15 would refute this target.
4. Applying such a gain independently to all the infinitesimal decreases gives a fixed extra factor at every level (10%). The deficit can tend to zero for tiny pairs, so this would need another idea.

The directed gain does not apply to a nearer target caught first while chasing on one ray. It is compatible with the two-target and fixed-list upper bounds because the new weight stays bounded near speed one. Every velocity in the closed unit ball is allowed. The proof tests changes of sign of a normalized difference and does not assume a monotone turn. At $v\downarrow0$ the deficit in the exponent tends to zero.

## PROVED · Functions and pair estimate

Use $s(x)=\sqrt{1-x^2}$ on $[-1,1]$, $f_v$ from [round 3](03-lower.md) and $F_v=f_v(-1)=\exp(\pi v/\sqrt{4-v^2})$. For $0<v\le1$, $0\le z\le1$ put
$$
 c_v(x,z)=\frac{x F_v\min(z,.9)}{f_v(x)},\qquad
 H(w)=\frac{2\sqrt{1+w}}{2+w},
$$
$$
 A_v(x,z)=\frac{v s(x)}{H(c_v(x,z))-v x s(x)},\qquad
 G_v(z)=\exp\left(\int_{-1}^1[A_v(x,z)-A_v(x,0)]\,dx\right),
$$
$$
 B_v=(2+F_v)\min_{0\le z\le1}
 \frac{1+F_v zG_v(z)}{1+(1+F_v)z}. \tag{17.2}
$$
The cap at $.9$ keeps every formula continuous on the closed domain. On the negative half, $f_v(x)\ge-F_v x$ by the radial minorant of round 3, so $c_v\ge-.9$. On the positive half $c_v\le F_1<8$ and $H(c_v)\ge H(8)=.6$ while $x s(x)\le1/2$. Here $F_1<8$ follows already from $\pi/\sqrt3<2$ and $e^2<8$. The derivative of $H$ has sign $-w$ and $H(0)=1$. Hence $G_v$ is nondecreasing in $z$, strictly greater than one for $z>0$. All functions, including the minimum, are continuous in $v$ up to 1.

At any common observation time $t$ of two surviving labels $i,j$, suppose the first hits satisfy $\tau_i<\tau_j$ and the **earlier** target has larger observed range. Set
$$
 \Delta=\rho_i(t)-\rho_j(t)>0,\quad a=(1-v)(\tau_i-t)\ge\rho_i(t),\quad z=\Delta/a.
$$
We claim
$$
 (1-v)(\tau_j-\tau_i)\ \ge\ F_v\Delta G_v(z). \tag{17.3}
$$
At a running time before $\tau_i$ put $D=|S_j-S_i|$, $q=(\rho_j-\rho_i)/D$ and $\lambda=(\rho_i+\rho_j)/(2\rho_i\rho_j)$. By the propagation inequality of round 3 and the radial minorant, $D f_v(q)\ge F_v\Delta$ at every such time from $t$ onwards. Also $\rho_i\le a$ by closing. Therefore for $w=qD/\rho_i$ the number $c_v(q,z)$ lies on the segment between 0 and $w$, so that
$$
 \frac{1}{\sqrt{\rho_i\rho_j}}=\lambda H(w)\le\lambda H(c_v(q,z)).
$$
The geometric identities of round 3 now give
$$
 D'/D=v\lambda s(q)^2,\qquad
 q'\le\lambda s(q)\big[H(c_v(q,z))-v q s(q)\big].
$$
They hold a.e. even for a path with arbitrary turns or waits. Define
$$
 \widehat f(x)=\exp\int_x^1 A_v(y,z)\,dy .
$$
With $z$ held fixed, $(\log(D\widehat f(q)))'\ge0$. Moreover on $-1<x<0$, $A_v(x,z)\le1/|x|$ by the positive $H$ in the denominator. Consequently $\widehat f(x)\ge|x|\widehat f(-1)$ for negative $x$, by integrating this bound from $-1$ to $x$. Thus $D(t)\widehat f(q(t))\ge\Delta F_v G_v(z)$ even when the initially observed labels are off axis. At $\tau_i$ we have $q\to1$ by noncontraction and continuity, and $D\to\rho_j(\tau_i)\le(1-v)(\tau_j-\tau_i)$. This proves (17.3). We never apply the bearing law at zero.

## PROVED · From one large fall to a charge for all duplicate levels

Let $A$ be a measurable set of observed ranges at $t$, each occurring at two or more distinct surviving labels. Let $L=|A|$. Then
$$
 \boxed{\quad (1-v)(T_{\rm path}-t)\ge B_v L.\quad} \tag{17.4}
$$
If $L=0$ this is immediate. Use the chronological scalar map of [round 15](15-lower.md) on the closure of the hit times of surviving labels. Write $M$ for its attained maximum on this compact set, and choose a maximizing time $\tau$. Let $M-\Delta$ be the minimum on the closed time set from $\tau$ to the end, attained at $\tau'$. Thus $0\le\Delta\le M$ and $M\ge L$. Put $a=(1-v)(\tau-t)\ge M$ by closing. The inequality (17.3) extends by continuity to a pair of times in the closure with a strict decrease, since they can be approximated by distinct actual times in the same order. Therefore
$$
 (1-v)(T_{\rm path}-t)\ge a+F_v\Delta G_v(\Delta/a). \tag{17.5}
$$
When $\Delta=0$ only the first term is used.

Every level in $A$ strictly below $M-\Delta$ must have both actual preimages before $\tau$. These levels have measure at least $(L-\Delta)_+$. Interpolate only up to $\tau$ as in round 15, adding the starting value 0 at $t$. The extension from that value to the first observed hit-time value respects both slope inequalities by closing. If the closed time set begins at $t$, the value there is already zero. Denote total upward and downward variation by $U,D_-$, so $U-D_-=M$. The slopes imply $a\ge U+F_v D_-$. By the downward-crossing part of the proof of (15.2), $D_-\ge(L-\Delta)_+$. Consequently
$$
 a\ge M+(1+F_v)(L-\Delta)_+
 \ge (2+F_v)L-(1+F_v)\Delta.
$$
This is exactly the extra charge for decreases preceding the maximum. No variation after the maximum was counted a second time. Set $z=\Delta/a$ in (17.5) and use this last inequality to obtain (17.4).

Apply (17.4) to the compact doubly covered set in the last section of round 15, at its fixed late observation time $MP$ in that proof's notation. The normalized measure is at least $2(\beta-\alpha)-3\epsilon$. First pass to the liminf along the bounded-budget sequence, then let the endpoint and measure losses vanish as in round 15. Continuity of $B_v$ at 1 gives the first inequality of (17.1). This also shows a strict gain over round 15 without any decimal computation. With $G_1$ replaced by 1 the minimized expression is strictly decreasing and equals $1+F_1$ at $z=1$ after including the prefactor. With $G_1$ present it increases strictly at that endpoint and at every $z>0$, so compactness gives $B_1>1+F_1$.

## PROVED · Rational comparison with 15

Use parameter 1 and abbreviate $F=F_1$, $f=f_1$. We have $F>6.13$ and $\exp(\pi/(3\sqrt3))>1.8$ by the elementary check below. On $0\le x\le1$,
$$
 F/f(x)\ \ge\ 1.8(1+x+x^2). \tag{17.6}
$$
Indeed the logarithmic derivative of $F/(f(x)(1+x+x^2))$ has the sign of
$(1+2x+3x^2)\sqrt{1-x^2}-(1+2x)$.
Squaring the positive sides gives difference $x^2(5+8x-x^2-12x^3-9x^4)$. The factor in parentheses divided by $x^2$ is strictly decreasing for $x>0$, so the minimum is at an endpoint. At 0 its value before logarithmic differentiation is $\exp(\pi/(3\sqrt3))$ by round 3 and at 1 it is $F/3$. This proves (17.6).

Discard the nonnegative negative-half contribution to $\log G_1(z)$. For $c\ge0$ we have $1-H(c)\ge c^2/(2(2+c)^2)$ by rationalization. Thus on the positive half the difference integrand is at least
$$
 \frac{s(x)}2\left(\frac{c}{(2+c)(1-xs(x))}\right)^2,
 \qquad c=1.8\min(z,.9)\,x(1+x+x^2).
$$
Use the 20 intervals $[j/20,(j+1)/20]$. For a lower sum replace $x$ by its left endpoint and $s(x)$ by the floor of the right-end value to hundredths, using both substitutions everywhere. Denote the sum by $L(z)$. On $[i/50,(i+1)/50]$ use $G_1(z)\ge1+L(i/50)$ and replace $F$ in (17.2) by $6.13$. The latter is legitimate because $(2+F)/(1+(1+F)z)$ is nondecreasing in $F$ for $0\le z\le1$. After multiplication by the positive denominator, comparison with 15 for twice the bound is affine on this interval. It suffices to check its endpoints.

[reversal17.py](certificates/reversal17.py) performs these rational operations and all 100 strict comparisons. It also bounds $\pi$ below by the alternating series in $\pi/4=4\arctan(1/5)-\arctan(1/239)$ (from tangent addition), $\sqrt3$ above by $1.73206$, and the exponential below by the sum through degree 13. All checks passed. This establishes $2B_1>15$, independently of numerical minimization.

## Checks, failures and ranking

* **Abandoned.** Partitioning into arbitrarily tiny decreases and seeking a fixed improvement on each. When $\Delta/a$ tends to zero the factor $G_v$ tends to 1. The preceding-maximum variation argument avoids this loss.
* The maximum and following minimum are points of the closed set of observed times. Taking an arbitrary pair of interior points of interpolated gaps in (17.3) would be unjustified.
* The expression $2B_1$ is a certified lower coefficient. The calculation does not identify an optimal path or rule out $T/(dP^2)\to\infty$.

**HEURISTIC ranking.**

1. A superquadratic lower bound, 70%. The coincidence of two arms in the scaling limit requires separation of a whole interval of labels. A quadratic construction refutes it.
2. A half-speed upper below $10^4 d$, 60%. The turn construction may be shortened if the true sweep dynamics permit larger slopes. A stronger fixed-speed lower bound would refute it.
3. C1, $\log(T/d)\le CP$, 50%. The $p$-th power introduced in landing is still the principal obstacle. A larger necessary logarithmic order would disprove it.
4. C3, a universal cubic lower bound, 40%. Every present pair weight stays bounded at speed one. A subcubic construction refutes the claim.
5. C2, $\log(T/d)=\Theta(P)$, 25%. The present estimates leave both polynomial and superexponential possibilities open.

**Most important missing lemma.** Show that a continuum of reversed pairs cannot all exploit the same near-minimal steering. The next round tests alternative upper constructions and bounds on the real sweep.
