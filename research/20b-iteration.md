# Round 20B · Amplifying the analytic width before the final power

**PROVED.** Put $L=\log p,\ M=\log L,\ \Delta=1/(LM)$. All estimates here are for sufficiently large $p$. Thresholds and constants in asymptotic estimates are absolute and not computed. Use the fixed constants of [part A](20a-spiral.md), with $d_0=1/4$ there.

## Starting arc

Use the first three legs of [round 2](02-upper.md) followed by **all three** operations of [round 12](12b-scales.md), except that the last long retreat also uses $F_*=p^2$. The estimates in (12.3), (12.6) and the paragraph following them give a real signed tangent $y/p$ with $y$ in an interval $I\subset[-2,2]$ of length bounded below, and radius holomorphic on the $c\Delta$ tube around $I$ bounded by $p^{250}$ in modulus. The last replacement $F_*=p^2$ is already covered by the long-retreat estimate (12.3). In that step $W_3=p^{200}$, so the stated polynomial bound is sufficient. We include the limiting endpoints in the analysis even if unoccupied.

Choose a direction with signed tangent $-4/p$ in these axes. Relative to this direction take as first input
$$
 u_0=\frac{y+4}{p(1-4y/p^2)},\qquad
 w_0=-\log u_0=L-\log(y+4)+O(p^{-2}) .
$$
This uses the ordinary tangent subtraction formula and is holomorphic with real logarithm on the real interval. After reducing the constant in the tube if needed, $|w_0-L|\le2$ and the derivative differs from $-1/(y+4)$ by $O(p^{-2})$ there.

## The repeated runs

Put $j_*$ equal to the largest integer with $\gamma^{j_*}\le p/100$, and set
$$
 l_j=L+20(\gamma^j-1),\qquad
 T_j=(l_{j+1}+\gamma l_j-k_0)/b
 \quad(0\le j<j_*).
$$
These positive logarithmic durations are fixed independently of the label. Start with a bound $B_0=p^{250}$ for the moduli of the radii. At step $j$ put
$$
 D_j=B_j e^{4(l_j+3\gamma^j)},\qquad
 B_{j+1}=3D_j e^{T_j}.
$$
Wait for $r_- D_j/V$. Take the control of part A with $D_0$ there replaced by $D_j$ and run for logarithmic duration $T_j$. Rotate and, when needed, reflect the axes before each step so that the zero of the previous tangent is the incoming direction $\theta_-$ and increasing input corresponds to increasing angle. At the end measure the outgoing tangent in the final frame from $\theta_+$ toward smaller angles as in (20.4). The new zero and sign are specified by the frame rotation at the known duration. There are no label-dependent choices of axes.

On the original tube we inductively have a holomorphic expression for the output data, with the physical range bounded in modulus by $B_j$ and
$$
 |w_j-l_j|\le 3\gamma^j . \tag{20.5}
$$
In fact the next normalized radius differs from $r_-$ by at most $e^{-4(l_j+3\gamma^j)}$ after the wait since waiting adds a common distance along each bearing. This is below $e^{-2\operatorname{Re}w_j}$. For sufficiently large $p$, $\operatorname{Re} w_j\ge L-20+17\gamma^j$ and $|\operatorname{Im}w_j|\le\operatorname{Re}w_j$. The expression
$$
 bT_j-\gamma\operatorname{Re}w_j
 \ge L-20+17\gamma^{j+1}-k_0
$$
exceeds $\operatorname{Re}w_j/4$ eventually, uniformly in $j$. Thus (20.4) applies, and the new radius in units of $D_j e^{T_j}$ is near $r_+<1$. The log recurrence is
$$
 w_{j+1}-l_{j+1}=-\gamma(w_j-l_j)+E_j,\qquad |E_j|\le C p^{-c}.
$$
There is no new loss of analytic neighborhood in this step. Dividing by $(-\gamma)^{j+1}$ and summing gives a total error bounded by $C p^{-c}/(\gamma-1)$. This proves the induction from $|w_0-L|\le2$ and shows that
$$
 \frac{w_{j_*}-l_{j_*}}{(-\gamma)^{j_*}}
 =-\log(y+4)+O(p^{-c'}) . \tag{20.6}
$$
This holds on the same tube with some $c'>0$. The derivative error on a half tube is $O(p^{-c'}/\Delta)=o(1)$. The use of complex time in (20.4) causes no change to the trajectory along the real interval. In particular equations such as the wait update for the radius also describe holomorphic continuations by agreement on the real interval.

Since $j_*=O(\log p)$ and $\sum_{j\le j_*} (l_j+\gamma^j)=O(p+\log^2 p)$, the final $B_{j_*}$ and total elapsed time are both at most $\exp(Cp)$, including the prefix. With $w=w_{j_*}$,
$$
 \frac{p}{100\gamma}<\gamma^{j_*}\le\frac p{100},\qquad
 c p\le\operatorname{Re} w\le |w|\le .25p
$$
for sufficiently large $p$. The exponential contraction near the sink is essential, as is the fact that the **ratio** of rates is strictly greater than one.

## Retreat, power and graph

For clarity first take
$$
 F=(C_* LM)^p,\qquad W=p^{10} B_{j_*}
$$
with a sufficiently large absolute $C_*>1$. Wait $W/V$, then use the two straight motions from [round 18D](18d-landing.md) along the final tangent zero. First run opposite to it at speed $V$ for $WF/(2V)$, then along it at unit speed for $pWF$. All parameters are common. The real incoming tangent is positive and survives the second run without contact.

Use the exact formulas there with $u=e^{-w}$, $\ell=-w$, $g$ the radius before the wait divided by $W$, and $\lambda_*=F^{-1/(2p)}$. The estimates apply directly with the following small changes. On the half tube $|u|\le e^{-cp}, |g|\le p^{-10}$, so $D=1+O(p^{-10})$ in the retreat equation, and the radius parameter $b$ of that equation differs from 1 by $O(1/F)$ (this $b$ is unrelated to the sink rate). The log tangent after retreat is $-w-\tfrac12\log F-\tfrac12\log D$. In (18.15), $\lambda/\lambda_*$ is now bounded above and away from zero in modulus since $|w|\le .25p$. The right-hand side for $\vartheta$ is still $O(p/F)$ and a strict contraction on $|\vartheta|\le1/4$, since $\lambda_*^{-1}=(C_* LM)^{1/2}\le p$ eventually. It gives the physical root, as $0<\lambda<1$ on the real interval. Thus the scaled graph formula in part 18D gives
$$
 X(y)=\exp\left(\frac{-w-\tfrac12\log n-\tfrac12\log D}p\right)+O(p^2/F),
 \qquad |Y(y)|\le C p^2/F ,\qquad n=2p-1. \tag{20.7}
$$
These bounds hold for the **exact** graph on a tube of size $c\Delta$. No oscillatory residual is needed.

We verify that it is safe to invert (20.7). Write $t_*=(-\gamma)^{j_*}/p$ with $1/(100\gamma)<|t_*|\le.01$. On a smaller tube, (20.6), Cauchy's estimate and (20.7) give
$$
 X' = X\,t_* /(y+4)+o(1)
$$
uniformly. Also $X$ there is uniformly close to a real positive number as $\Delta\to0$ by (20.6), and $X\in[.7,1.1]$ on the real interval by the bounds on $w$. Therefore the real part of $X'$ has a fixed sign for the given $p$ and modulus bounded below by an absolute constant. Integrate on segments and use the inverse-disc argument of [round 2](02-upper.md). After dividing $X,Y$ by the real maximum $b_*=\max_I X$, all real targets lie on a graph over $[b_{\rm left},1]$ with $b_{\rm left}>1/2$, holomorphic on a $4\rho$ tube for $\rho=c_2\Delta$ with a sufficiently small absolute $c_2>0$, height bounded there by $C p^2/F$. The constants $c_2$ and the height constant can be chosen independently of the fixed $C_*$ since the estimates above only needed $\lambda_*^{-1}\le p$ and $\log F=O(p\log p)$, both with uniform bounds eventually.

Apply (18.4) with the second height zero. For $C_*$ large enough,
$$
 (C p^2/F)(C_1/\rho)^{p+1}\le C_0^{-p}
$$
for all sufficiently large $p$, since $\rho^{-1}=LM/c_2$ and polynomial factors are bounded by $2^p$ eventually. Use the real extension and sweep in [round 18A](18a-real.md). The virtual interval preceding the first actual target is what allows a single logarithm without subtracting a real endpoint inside the power substitution.

## Specifying choices and time

One may make the final scale choice without the uncomputed constants as follows. In part 18A the sweep solution is specified by fixed successive characteristic integrals. Search positive integers $C_*,j$ by increasing sum, using width $\rho=2^{-j}/(LM)$. Test the exact graph for a single real chart with $b_{\rm left}>1/2$ and continuation to the cutoff interval, and apply the explicit cutoff of part 18A. Require $b_*\le2,\ \lambda_*<1$, and the following finite family of bounds on the resulting initial field and the expression (18.2). Take $m_0=2(\|i\|_\infty+\operatorname{Lip}i)$, requiring $m_0\le1/20$. If $m_0=0$ use a straight chase. Otherwise require
$$
 \sup_{\|Z\|\le m_0}|U|\le .001,\quad
 m_0\sup_{\|Z\|\le m_0}\|DU\|\le .001,\quad
 m_0\sup_{\|Z\|\le m_0}\|D^2R\|\le .001 .
$$
Use the maximum norm on the finite vector as in part 18A and test on the real polydisc. These inequalities imply the sup and spatial bounds used in (18.3) with the required $.01$ margins by Taylor's formula and $\min(w,2)/w\le1$ for $w>0$. For instance $|G|\le .001m_0$ and $|G_x|\le.0015m_0$. The Lipschitz estimates in the input need only be finite for fixed $p$. This rule works eventually for a fixed pair by the proof above, increasing the absolute constant in the small-data test when necessary. It is a specification in terms of exact functions, with no claim of an effective test of arbitrary analytic continuation.

The final waits and runs cost $O(pWF)$ and the physical sweep costs at most $2p\,(2p WF\lambda_* b_*)$. The entire time is bounded by $\exp(O(p)) F$. The early first hit is as in round 2 and all subsequent laws up to the final run are at speeds at most $V$ for Harry. The final run approaches a virtual direction. The exact graph is swept by the prescribed path independently of the realized label. All hits are first contacts or earlier, with the relative equation imposed only while the distance is positive. Scaling and dilating to the actual $d,v$ proves
$$
 T(v)/d\le (V/v)(C\log p\,\log\log p)^p .
$$
