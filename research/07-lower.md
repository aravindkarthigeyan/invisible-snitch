# Round 7 · A joint lower bound and a larger class of straight legs

All finite bounds below use units of $d$. Write $P=1/(1-v)$ without rounding and $p=\lceil P\rceil$. Continue with $f,m,c,b,F,Z$ from [round 3](03-lower.md). In particular $Z=(1-v)(T_{\rm path}-t_*)$ in physical units, $F=f(-1)$ and $b=(1+F)/2$. This round uses $\mathcal P$ for the hull perimeter.

| Range | Lower | Upper | Status |
|---|---|---|---|
| Circle, $0<v<1$ | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED using QUOTED G1 and E5 |
| Circle, $v=1/2$ | $D_{\rm pow}\simeq33.195803$ | $U_2$ | NUMERICAL evaluation of a PROVED bound |
| Circle, $v\uparrow1$ | $\liminf T/(dP^2)\ge1/J(1)\simeq6.513465$ | $\log(T/d)\le2p\log p+O(p)$ | PROVED, decimal NUMERICAL |
| Circle, $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |
| Circle, $0<v\le0.0058$ | first row | $U_s$, also $10.13$ at or below $0.00006$ | QUOTED upper inputs |
| Long early constant-velocity leg of duration $dD$, $P/\log P\le D\le P/8$ | also $10^{-5}DP\log P$ | see [part B](07b-prefix.md) | PROVED for sufficiently large $P$ with opening condition there |

## HEURISTIC selection

1. A single family of supporting lines couples the length and radial constraints of round 3 (90%). Each is sharp in a different direction. A failure to cancel endpoint terms would defeat the improvement. This targets the large-speed coefficient.
2. The elementary range cap $d+(1+v)t$ strengthens G1 at moderate speeds (95%). It matters before the diameter estimate takes over. A missing sign in the support derivative would defeat it. This targets $v=1/2$.
3. Round 5 extends to any long early constant-velocity leg after an arbitrary bounded opening (75%). The axial invariant is independent of the initial circle. A pre-shaped radial segment already exponentially close to the axis would defeat the continuation step. This excludes a larger family of quadratic strategies.
4. A uniformly analytic backward curve by itself rules out a quadratic deadline (25%). Two sides of a thin region can be nearly a folded analytic parametrization. That geometry is a test of any proof using only the limiting shape. This would rule out unrestricted C5.

**Tests.** At $v=0$ all supporting-line costs tend to the ordinary Euclidean cost. No claim of a strict gain from the power law is made at $v=0$. The first two estimates allow arbitrary waiting, turning and variable speed. In the third, a very slow constant-velocity leg forces a delay via the first-hit label even before analytic continuation is needed. The argument crucially uses intermediate labels and fails for finite sets as required by C4. I pursued the first three conjectures. The last one needs a genuinely dynamical obstruction.

## PROVED · Early perimeter growth

At any pre-hit time every range is at most $d+(1+v)t$ by the speed limits. Therefore [G1, steps 3–4](../record/tex/sec_G.tex#L50), as used in round 3, yields
$$
 \mathcal P'\ge v\mathcal P/R\ge\frac{v\mathcal P}{d+(1+v)t},
 \qquad \mathcal P(t)\ge2\pi d\left(1+(1+v)t/d\right)^{v/(1+v)}.
$$
Here $R$ is the largest range. Integrate the logarithmic derivative for the second inequality. Taking the left limit at $dP$ and using $Z\ge c\mathcal P$ from (3.3) gives
$$
 \frac Td\ge D_{\rm pow}(v)=\frac{1+2\pi c(2/(1-v))^{v/(1+v)}}{1-v}.
$$
At $v=1/2$ this is $2+4\pi c(1/2)4^{1/3}$.

## PROVED · The coupled cost

For $m<y\le1$ take the positive-side tangent at $y$. Put
$$
 a=f(y)-y f'(y),\qquad u=-f'(y),\qquad
 j=(F-a-u)/2,\qquad k=(F-a+u)/2 .
$$
Then $j>0$ by strict decrease of $f(y)-(1+y)f'(y)$ for positive $y$. The tangent on $[0,1]$ and the chord from $(-1,F)$ to $(0,a)$ on $[-1,0]$ give
$$
 f(q)\ge a+j|q|-kq,\qquad k\le a+j.
$$
Indeed $f$ is concave on the negative side, $a\le f(0)$ and $u/a=v\sqrt{1-y^2}\le1$. Use (3.1) and sum chronologically. This time refine one partition for both length and scalar variation before taking suprema, since refinement cannot reduce either sum and both coefficients are positive. Apply the crossing lemma of round 3, with $k\le a+j$ cancelling the endpoint difference. Thus if $r$ is the smallest range at the current time,
$$
 Z\ge a L+2j(R-r)\ge a\mathcal P+2j(R-r). \tag{7.1}
$$
This uses no assumption of convexity of the front.

Define
$$
 g(y)=\frac{yF+f(y)}{1+y},\qquad g(m)=c,\quad g(1)=b .
$$
Here $g'(y)=2j/(1+y)^2>0$ on $(m,1]$ and the formula at $m$ follows from the balancing equation. At perimeter ratio $x=\mathcal P/Z$ between $1/b$ and $1/c$, take $y=g^{-1}(1/x)$. Relation (7.1) gives
$$
 \frac R{\mathcal P}\le \frac{y}{1+y}+\frac r{\mathcal P}
$$
because $(g(y)-a)/(2j)=y/(1+y)$. At the upper endpoint use the left limit when integrating. The choice is optimal for this family since differentiating $(1-a x)/(2j)$ in $y$ gives a derivative of the sign of $xg(y)-1$ on $(m,1)$.

## PROVED · Integrating the residual range

Set $e=(1-v)/v$ in this calculation only. Define an explicit quadrature
$$
 J(v)=\frac1{2b}+\int_{1/b}^{1/c}(b x)^e
   \frac{g^{-1}(1/x)}{1+g^{-1}(1/x)}\,dx .
$$
Then
$$
 \boxed{\qquad \frac Td\ge D_7(v)=\frac{1+(\pi+v/(1-v))/J(v)}{1-v} .\qquad} \tag{7.2}
$$
To prove it let $t=t(x)$ be the inverse perimeter time on its range from $x_0=2\pi d/Z$ to $x_*=\mathcal P(t_*^-)/Z\le1/c$. Since $\mathcal P'\ge2v$ a.e. and the perimeter is Lipschitz, the inverse is Lipschitz and the inverse derivative rule holds a.e. (Lipschitz maps send null sets to null sets). Put $Y(x)=v(t_*-t(x))/Z$. Then $Y(x_*)=0$ and $-Y'\le1/2$. The first-hit label gives $r\le(1-v)(t_*-t)$ so for $1/b<x<x_*$,
$$
 -Y'(x)\le R/\mathcal P\le \frac{g^{-1}(1/x)}{1+g^{-1}(1/x)}+\frac{eY(x)}{x}.
$$
Multiply by $(b x)^e$ and integrate backward from $x_*$. If $x_*\ge1/b$, this bounds $Y(1/b)$ by the integral in $J$. Also $x_0\le1/b$. In fact by E5 and (3.3) we have $Z\ge 2\pi c d/\sqrt{1-v}$. From $k_{\rm old}/c\le v$ in (3.2) and $F\ge1+v$,
$$
 b/c\le(1+v)(1+1/F)/2\le1+v/2\le1/\sqrt{1-v}.
$$
Thus the remaining interval costs at most $(1/b-x_0)/2$. When $x_*<1/b$ this last bound alone works. We get $v t_*+\pi d\le J(v) Z$. Substitute $t_*\ge dP$ to obtain (7.2).

The functions in the integral extend continuously to parameter $v=1$ with $e=0$. This follows from strict monotonicity and compactness for the inverse, or substitute $x=1/g(y)$ before taking the limit. Integration by parts after that substitution gives the exact leading lower coefficient
$$
 \liminf_{v\uparrow1}\frac{(1-v)^2T(v)}{d}\ \ge\
 \left(\frac{m(1)}{(1+m(1))c(1)}
 +\int_{m(1)}^1\frac{dy}{(1+y)(yF(1)+f_1(y))}\right)^{-1},
$$
where $f_1$ denotes the round 3 weight at $v=1$. This is a strict improvement over the earlier coefficient because at $e=0$ the previous integrand on $(1/b,1/c)$ was $1/(2bx)$, and the new one is strictly smaller. Indeed $g(y)>2by/(1+y)$ for $y<1$ since $f(y)>y$. The lower bound remains quadratic.

The separate [long straight leg argument](07b-prefix.md) and the updated conjectures follow.
