# Round 23A · Three targets during a reversal

**PROVED.** The claim in this file is a universal high-speed estimate for three labels satisfying the stated conditions. The numerical inputs to its proof are exact inequalities verified by the integer arithmetic in [part B](23b-certificate.md). Notation in this part is local.

## Statement and preliminary costs

Consider any sequence with $v\uparrow1$. Use common units for space and time, starting at a common observation time, written as time zero here. Three targets $k,i,j$ are alive then and will be caught in that order at times $\tau_k<\tau_i<\tau_j$. Write $r_l=|S_l-H|,\ e_l=(S_l-H)/r_l,\ u=H'$ a.e., and
$$
 D=|S_j-S_i|,\quad A=|S_i-S_k|,\quad
 q=(r_j-r_i)/D,\quad p_0=(r_i-r_k)/A .
$$
Use $f_v,F_v=f_v(-1)$ of [round 3](03-lower.md). Put
$$
 W=(1-v)(\tau_j-\tau_i),\qquad E=(1-v)(\tau_i-\tau_k)-A(0).
$$
Assume

1. $r_i(0)-r_j(0)=1,\ q(0)\to-1,\ A(0)\ge1-o(1)$,
2. $(1-v)\tau_i$ is bounded by a fixed constant, $\limsup W<7,\ \limsup E<1/2$.

Then
$$
 \boxed{\qquad\liminf\big(E+5\log(W/F_v)\big)\ge .74 .\qquad} \tag{23.2}
$$
The ranges, distances and durations may be rescaled simultaneously before applying this statement. All asymptotic error constants below are uncomputed.

The proof uses two nonnegative costs. First, $(\log(D f_v(q)))'\ge0$ up to $\tau_i$ by (3.1). The maximum accumulated increase is at most $\log(W/F_v)$ because $D(0) f_v(q(0))\ge F_v$ by the radial minorant, and $D(\tau_i)\le W$. In particular $D\le W$. Second, use the absolutely continuous function
$$
 C(t)=\begin{cases}
 A(t), & t\le\tau_k,\\
 r_i(t)+(1-v)(t-\tau_k),& \tau_k\le t\le\tau_i .
 \end{cases}
$$
The two expressions agree at $\tau_k$. This function is nondecreasing by noncontraction before the switch and the range equation afterwards. Its total increase is $E$.

On $[0,\tau_k)$, use (3.1) for $k,i$ to get
$$
 A f_v(p_0)\le A(0)+E,\qquad f_v(p_0)\le1+E/A(0).
$$
Hence $p_0>.6$ eventually. Here $f_1(.6)>1.5$ by [part B](23b-certificate.md), the inequality is strict in the limit, and $f_v$ is decreasing. In particular $r_k<r_i$ throughout this period.

## Selecting a turn with a consistent sign

Fix $0<\epsilon<.01$. From $q(0)\to-1$ and $q(\tau_i)=1$, take the first time $q=\cos\epsilon$ and the last preceding time $q=-\cos\epsilon$. Use the whole intervening interval for now. Its endpoints precede $\tau_i$. Denote $\arccos q$ by $\beta$, put $s=\sin\beta$ and use the clock
$$
 d\lambda=\frac{v(r_i+r_j)}{2r_i r_j}\,dt .
$$
Then $(\log D)_\lambda=s^2$ by the chord equation. Hence the interval has clock length at most $\log 7/\sin^2\epsilon$. Also $r_i\le(1-v)\tau_i$ by closing. Since $dt/d\lambda\le2r_i/v$, its physical length is bounded for fixed $\epsilon$. At its start
$$
 r_i\ge D(1+\cos\epsilon)/2\ge (1+\cos\epsilon)/2.
$$
Indeed $r_i+r_j\ge D$, and $D\ge D(0)\ge1$. Range drops by at most $1-v$ per unit time. Thus throughout the interval
$$
 r_i\ge 1-O(\epsilon^2)-o_\epsilon(1),\qquad D/r_i<7 \tag{23.3}
$$
for sufficiently small $\epsilon$ and all sufficiently late indices. The little-oh is first in the sequence index, with $\epsilon$ held fixed. The strict bound on $\limsup W$ is used here.

If the two bearings $e_i,e_j$ are ever antipodal on this interval, **start instead at their last antipodal time** on it. That cannot be the terminal time for small $\epsilon$, since at antipodality $r_i=D(1-q)/2$ contradicts (23.3) there. In the open interval after this selection $N=(S_j-S_i)/D$ is neither parallel nor antiparallel to $e_i$. Collinearity away from antipodality would give $|q|=1$. Reflect the plane if needed so that $\phi$, the angle from $e_i$ to $N$, lies in $(0,\pi)$ on this open interval. Extend continuously to the selected endpoints. Write $\beta_0$ for the new initial $\beta$. We have used no monotonicity of the intervening angle.

## Geometry in this clock

Let $t_0=D/(r_i+r_j)$, a scalar distinct from physical time, and put
$$
 m=1+qt_0,\quad h=\sqrt{1-q^2 t_0^2},\quad
 b_0=\sqrt{1-t_0^2},\quad P_0=q s .
$$
Thus $m=2r_j/(r_i+r_j)$ and $dt/d\lambda=r_i m/v$. The angle $\phi$ satisfies
$$
 \cos\phi=\frac{q-t_0}{1-qt_0},\qquad
 \sin\phi=\frac{b_0 s}{1-qt_0},\qquad
 M_0=\phi-\beta=2\arctan\frac{y s}{1-yq},\quad
 y=\frac{t_0}{1+b_0}. \tag{23.4}
$$
The cosine follows by squaring $r_j e_j=r_i e_i+D N$. For the last identity, $t_0=2y/(1+y^2)$ and $e^{\mathrm i\phi}=(e^{\mathrm i\beta}-y)/(1-y e^{\mathrm i\beta})$ by the two trigonometric formulas. In particular $0\le M_0\le\pi-\beta$.

For a vector $a$ use $a^\perp$ for its positive quarter turn. Define
$$
 Z=-u\cdot e_i^\perp,\qquad
 K=u\cdot\frac{e_i-e_j}{|e_i-e_j|},\qquad B=-\beta_\lambda .
$$
The preceding formulas give
$$
 B=hK/v-P_0,\qquad
 m Z/v=b_0P_0+B-(M_0)_\lambda,\qquad
 K=\frac{t_0s}{h}\,(u\cdot e_i)+\frac{b_0}h Z . \tag{23.5}
$$
In detail, $|e_i-e_j|=Ds/\sqrt{r_i r_j}$, $(r_j-r_i)'=u\cdot(e_i-e_j)$, and $(\log D)_\lambda=s^2$ give the first identity. The angle of $e_i$ has clock derivative $mZ/v$. The angle of $N$ has physical derivative $v q\sin\phi/r_j$ by taking the determinant with $N$ in the derivative of the chord. Its clock derivative is therefore $b_0 P_0$, proving the second identity. For the last one project $(e_i-e_j)/|e_i-e_j|$ onto $e_i$ and $-e_i^\perp$. In particular $(u\cdot e_i)^2+Z^2\le1$. The angles of $N$ and $e_i$ admit absolutely continuous lifts on the interval. Thus $\phi$ is absolutely continuous through a possible initial antipodal point.

Before $\tau_k$, let $L=(S_i-S_k)/A$, $\alpha$ the signed angle from $e_i$ to $L$, and $z=r_k/r_i$. Use the principal angle since
$$
 \cos\alpha=p_0+\frac{A(1-p_0^2)}{2r_i}\ge p_0>.6.
$$
Expanding $1-\cos^2\alpha$ gives
$$
 \sin^2\alpha=(1-p_0^2)\left(z-\frac{A^2(1-p_0^2)}{4r_i^2}\right)
 \le z(1-p_0^2).
$$
Taking the determinant with $L$ in $(S_i-S_k)'=v(e_i-e_k)$ gives physical angular derivative $v p_0\sin\alpha/r_k$ for $L$. Hence
$$
 \alpha_\lambda=m(p_0\sin\alpha/z-Z/v),\qquad
 C_\lambda=A m\frac{1+z}{2z}(1-p_0^2)
 \ge A m\frac{1+z}{2}\left(\frac{\sin\alpha}{z}\right)^2 . \tag{23.6}
$$
After $\tau_k$ use $L=e_i$, $\alpha=0$ and $C_\lambda=r_i m(1-u\cdot e_i)/v$. The change is continuous at $\tau_k$, since $L\to e_i$ there. For each individual instance absolute continuity of $L$ follows from $A$ bounded away from zero and the Lipschitz paths before the hit. There is no singular term at this switch.

## A weighted comparison of the two turns

Let $F=s^2 f(q)$ and $G=s^2 g(q)$ with
$$
 f(q)=.61+.25q+.54q^2+.38q^3,\qquad
 g(q)=.41+.15q+.50q^2 .
$$
Both are positive on $[-1,1]$ by grouping the constant and linear terms, then the quadratic and cubic terms. Primes on $F,G$ mean differentiation **in $\beta$**. For $m>0$ write
$$
 \mathcal P(B)=\max\left\{\frac{mF^2}{2},
 \frac{(m r F-1.18 F' B)^2}{4m}\ \ (r=.6,1)\right\}.
$$
We claim, in integrated form on the selected interval,
$$
 C_\lambda-(F\alpha)_\lambda\ \ge\
 mF Z/v-\mathcal P(B)-\text{error}, \tag{23.7}
$$
where the total error is $O(\epsilon^2)+o_\epsilon(1)$.

Indeed, before the switch put $Y=\sin\alpha/z$ and $a_\alpha=\alpha/\sin\alpha$ with continuous value 1 at zero. Then $1\le a_\alpha\le1.18$, since $|\alpha|\le\arccos(.6)<.94$ and $x/\sin x$ is increasing there, with value below $.94/.8$ at the upper angle $\arccos(.6)$. In (23.6) complete the square in $Y$ to bound the loss from $mF Z/v$ by
$$
 \frac{(m p_0 F - F'B\,z a_\alpha)^2}{2 A m(1+z)} .
$$
For fixed $p_0,a_\alpha$ this expression apart from $1/A$ is convex in $z$ by the quadratic-over-linear formula, so the maximum on $[0,1]$ is at an endpoint. At zero it is at most $mF^2/2$. At one the maximum over $p_0\in[.6,1]$ and $a_\alpha\in[0,1.18]$ is at a corner by convexity. These give precisely the bounds in $\mathcal P$. The factor $1/A\le1+o(1)$ follows from $A\ge A(0)$. For fixed $\epsilon$ the clock length and $\mathcal P$ are bounded, since $m\ge1-\cos\epsilon$.

After the switch $1-u\cdot e_i\ge Z^2/2$ and completing the square gives loss at most $m F^2/(2v r_i)$. Use (23.3) and $\int s^2 d\lambda\le\log7$ to get the stated error, since $F^2\le C_1s^4$ for a fixed uncomputed constant. This last integral bound prevents an error of order $\epsilon^2$ per unit clock time from accumulating over an interval of order $\epsilon^{-2}$.

For $\Xi=\log(D f_v(q))$,
$$
 \Xi_\lambda=s^2\left(1-\frac{vB}{1-vP_0}\right).
$$
Decompose $mFZ/v=m(F-G)Z/v+G(b_0P_0+B)-(GM_0)_\lambda-G'M_0 B$ by (23.5). The scalar inequality of [part B](23b-certificate.md) now gives
$$
 C_\lambda+5\Xi_\lambda\ \ge\
 J(\beta)B+(F\alpha-GM_0)_\lambda-\text{error}. \tag{23.8}
$$
The function $J$ is specified precisely there. It is a bounded piecewise smooth function. In applying that scalar inequality one can replace $v$ by 1 in the algebra after decomposing the derivative, with $B$ replaced by $hK-P_0$. This has uniform error $O_\epsilon(1-v)$ per clock time, since $m$ is bounded below, $1-vP_0\ge1/2$, and all other scalars are bounded for fixed $\epsilon$. The time integral is $o_\epsilon(1)$. No trajectory of the limiting speed has been postulated.

## End terms

Integrating $J B$ gives $\int_\epsilon^{\beta_0}J(\beta)\,d\beta$ even with an arbitrary number of changes in direction. Use the absolutely continuous primitive and the chain rule on each smooth piece, with the derivative of $\beta$ zero a.e. on breakpoint levels. The terminal value of $F\alpha-GM_0$ is $O(\epsilon^2)$. Without a cut at antipodality, $\beta_0=\pi-\epsilon$ and the initial boundary term is also $O(\epsilon^2)$. Then (23.8) gives at least $\int_0^\pi J-O(\epsilon^2)-o_\epsilon(1)$.

At a last antipodal time, $q\le .72$ by (23.3) and $r_i=D(1-q)/2$. Also
$$
 f_v(q)\ge F_v(1-q)/2,\qquad r_i\le W/F_v<1.15 .
$$
The first follows by logarithmic differentiation of $f_v(q)/(1-q)$, whose logarithmic derivative is $(1-vs)/((1-q)(1-vqs))\ge0$. The last strict bound holds eventually since $F_v\to e^{\pi/\sqrt3}>6.1336$. If before the switch, then
$$
 \cos\alpha\ge p_0+\frac{(1-o(1))(1-p_0^2)}{2(1.15)}
 \ge .6+\frac{.64}{2.3}-o(1)>\cos(.51),
$$
using monotonicity of the displayed lower bound and $\cos(.51)\le1-.51^2/2+.51^4/24$. After the switch $\alpha=0$. Thus the integral in (23.8) is at least
$$
 \int_0^{\beta_0}J+G(\beta_0)(\pi-\beta_0)-.51 F(\beta_0)
       -O(\epsilon^2)-o_\epsilon(1).
$$
Here $M_0=\pi-\beta_0$ at antipodality. Both this lower expression without errors and the full integral in the case without a cut exceed $.74$ by [part B](23b-certificate.md). We only used a subinterval of two nonnegative accumulated costs. Take the liminf for every sufficiently small fixed $\epsilon$, then let $\epsilon\downarrow0$ to prove (23.2).
