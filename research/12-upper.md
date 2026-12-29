# Round 12 · Balancing the angular distortion

**PROVED.** For sufficiently large $p=\lceil1/(1-v)\rceil$, let $L=\log p$, $M=\log L$, $V=1-1/p$. One has
$$
 \boxed{\quad T(v)/d\le U_{12}=\frac Vv (C p L M)^p .\quad} \tag{12.1}
$$
Here $C$ is an absolute constant **not computed**, and the threshold is also **not computed**. The construction below specifies a way of choosing the last scale without that constant. In particular
$$
 \log(T/d)\le p\log p+p\log\log p+p\log\log\log p+O(p).
$$
This improves the second term of [round 10](10-upper.md), whose coefficient was 36. The upper bound still has the same leading order for its logarithm. The proof is by estimates on real analytic maps, with complex extensions only for derivative control.

| Range | Lower for $T/d$ | Upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs [round 7](07-lower.md) |
| $v\uparrow1$ | $(C_{11}-o(1))/(1-v)^2$ | $U_{12}$ | PROVED [round 11](11-lower.md) and here |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED |
| $0<v\le1/2$ | first row | also $U_8$ and the quoted slower-speed bounds in [baseline](00-baseline.md) | PROVED and QUOTED |
| Early line or long straight leg restrictions | see [round 9](09-lower.md) and [round 7](07b-prefix.md) | none used here | PROVED for those classes |

## HEURISTIC selection

1. The first two angular defects have local disc radii proportional to $p^{-1}$ plus the distance to the defect (90%). The old location was off by $O((\log p)/p)$. More singularities would defeat this. Saves the first log loss.
2. A short opposite run before a long retreat reduces the loss per adjustment to $O(\log p)$ (80%). Direct long retreat saturates the angle coordinates near the ends. Vanishing normalized derivative would refute it. Saves several powers of log.
3. After two such adjustments, all the excess distortion is near one end and can be separated by a third adjustment (70%). Two independent distant compressed regions would be an obstruction. This targets a coefficient of 1 in the second term.
4. A single orientation-preserving angular reparametrization yielding a uniform analytic tube in the final power coordinate suffices for C1 (20% for this route). The angular map would need exponential variation somewhere. Repetition of the residual counterexample of [round 4](04-upper.md) would defeat the proposed construction.

**Tests.** The first three are for a full angular interval, not a finite set. All extra straight runs at speed $V$ allow the axial label to remain at positive radius, and endpoint parameters are tracked even where a real label is missing. At $v\to0$ no improvement is predicted. The mathematical difficulty at $v\to1$ is uniformity across the angular interval. Circular paths play no role. The fourth idea is left open.

## PROVED · Sharpening the first two angular neighborhoods

Use the first three legs of round 2, and the notation of [round 10, part A](10-upper.md). All implicit constants in this round are absolute, not computed. The notation $\lesssim$ means bounded above by an absolute constant times the right hand side, and $\asymp$ means both inequalities. Use two marks $\pm c$ again, but this time $c$ is the **actual** $y$ at $w=1/p$, $x>0$. Write $z_c=(1/(2p^2))^{1/n}$ there. We have
$$
 \delta(y)\ \gtrsim\ \min(1,p^{-1}+\operatorname{dist}(y,\{-c,c\})),
 \qquad |P_3|\le p^2 . \tag{12.2}
$$
Here $\delta$ denotes an available disc radius at a real center for the analytic range function. As before both marks and both endpoints have mutual separations bounded below.

For $w\ge1/p$ use the center charts from round 10, but observe now
$$
 |z-z_c|\lesssim\log(pw)/p\lesssim w,\qquad |r-r(z_c)|\lesssim w
$$
at the real center, by the power formula and the denominator bound. Consequently $|y-c|\lesssim w$ on the positive side and the available inverse radius is a constant times $w$. For $0\le w\le1/p$, use a disc in $z$ of small constant times $p^{-1}+z_c-z$. Throughout, $|z_{\rm complex}|\le z_c+O(1/p)$ so $|2p z_{\rm complex}^n|\lesssim1/p$ and the derivative of that power is bounded. All expressions for $x,r,B$ have bounded derivatives there. At the center $r'\ge1-w$, $x'\le0$, $B_x>0$ and $B_r$ is bounded above by a strictly negative constant. Thus the derivative of $B$ in $z$ is bounded away from zero in magnitude there. Use the local inversion estimate of round 2 and $|y-c|\lesssim z_c-z$. This proves (12.2), also by reflection on the other side.

## PROVED · One angular adjustment

Here is the repeated operation. Its input tangent is $\beta y$ for $|y|\le2$, where $\beta=1/\sqrt{2p-1}$ or $1/p$. Assume that on discs with available radii $\delta(y)\in[p^{-2},1]$ the incoming radius is bounded by $p^{d_0}$, $d_0$ fixed. The center $c_*$ can be any point of the interval, including an endpoint. Use a number $S$ equal to $p^4$ or $L^2$, and write $m=\log S$, $J=\log m$, $A=\log(S/\beta)$. For the final operation choose $F_*$ large as specified below. For the others take $F_*=p^2$.

There are three runs, each preceded by a wait $W_i/V$, with $W_i=p^{d_0+20i}$, $i=1,2,3$. All speeds during runs are $V$.

| Run | Heading | Duration |
|---|---|---:|
| Approach | current bearing at $c_*$ | $W_1 A/V$ |
| Short retreat | opposite | $W_2 J/(2V)$ |
| Long retreat | same as short retreat | $W_3 F_* /(2V)$ |

Write $x$ for the normalized angular coordinate after the operations, so that the physical tangent from the approach direction is $x/\sqrt{F_*}$. We prove monotonicity and the following pointwise transfer of analytic radii for the new range function:
$$
 \delta_{\rm new}(x(y))\ \gtrsim\
 \frac1m\min\left(1,\frac{\delta(y)}{|y-c_*|+S^{-1}}\right) . \tag{12.3}
$$
The output $|x|\le2$. On any part with $|y-c_*|\ge m^{-2}$, one also has
$$
 |x|\gtrsim1,\qquad
 \frac{c_0}{m|y-c_*|}\le x'(y)\le\frac{C_0}{m|y-c_*|} \tag{12.4}
$$
for absolute positive $c_0,C_0$. Signs agree with $y-c_*$. The same estimates hold on $|y-c_*|\gtrsim m^{-1}$ for large $m$. The range after the long retreat differs from $W_3 F_*$ by at most $O(W_3(1+\log F_*))$ on the new discs.

### Approach

Put $u=(y-c_*)/(1+\beta^2 c_* y)$ and let $q$ be the outgoing tangent. The analog of (10.1) is
$$
 \phi(q):=q e^{q^2/2}=S u e^{E(u)},\qquad
 E=\beta^2 u^2/2+A\left(\frac{1+\beta^2 u^2}{1+g}-1\right),
$$
where $W_1(1+g)$ is the radius after the wait. We have $|g|\le p^{-20}$, so $E,E'=o(1)$ on the discs in $u$ of a sufficiently small constant times $\delta(y)$ by Cauchy. Thus $u e^E$ is increasing with derivative $1+o(1)$ and has an inverse on discs of radius comparable to $\delta(y)$, as in round 10. The real $|q|\le3\sqrt m$ and
$$
 |\phi'(\zeta)|\lesssim (1+|q|)(1+S|u|)\qquad
 (|\zeta-q|\le1/(1+|q|)).
$$
This follows by bounding the change in the real part of the exponent by a constant and using the defining equation when $|q|\ge1$. It follows that the radius as a function of $q$ is analytic on discs of radius
$$
 d_q=\frac{c_1}{1+|q|}\,\min\left(1,\frac{\delta(y)}{|y-c_*|+S^{-1}}\right)
$$
for small absolute $c_1>0$, with bound $O(W_1 m)$ by (10.1). These radii are $\ge p^{-3}$ for large $p$. At $|y-c_*|\ge m^{-2}$, $|q|\asymp\sqrt m$ and $dq/dy\asymp 1/(\sqrt m |y-c_*|)$ by the derivative of $\phi$.

### Short retreat

Write $g_2$ for the last radius divided by $W_2$, $j=J/(1+g_2)$. We have $g_2,g_2'=O(p^{-15})$ on half the discs by the preceding bounds. The new tangent $r$ and a positive factor $D$ satisfy
$$
 r=q/\sqrt D,\qquad D-1+q^2\log D=j(1+q^2).
$$
This is the equal-speed retreat formula. For real $q$,
$$
 1+j\le D\le e^j\asymp m,\qquad D\asymp m\ \text{if }q^2\asymp m.
$$
Indeed evaluate the increasing left hand side at the two bounds. Also $j-\log D=(D-1-j)/q^2\le e^j/q^2$ when $q\ne0$, giving the last assertion and $q^2/D=O(1)$: if $q^2\ge D$, the same formula gives $D\ge e^{j-1}$. Consequently $|r|$ is bounded. Direct differentiation gives
$$
 r'=\frac{1+j+q^2-q(1+q^2)j'/2}{\sqrt D(D+q^2)} . \tag{12.5}
$$
We need $r'\gtrsim (1+|q|)/m$. For $|q|\le1$, $D\lesssim 1+J$ gives it directly. For $Q=q^2\ge1$, put $B=1+\log(10m/Q)$, which is positive since $Q\le9m$. If $D\ge Q$, then $D=1+j+Q(j-\log D)\lesssim Q B$, using $1+J\lesssim Q B$. The bound $D\lesssim Q B$ also holds when $D<Q$. Thus $r'\gtrsim 1/(\sqrt Q B^{3/2})\gtrsim\sqrt Q/m$ since $Q B^{3/2}\lesssim m$ (maximize $e^{-t}(1+t)^{3/2}$ for $t\ge0$). For $Q\asymp m$ one has $r'\asymp1/\sqrt m$.

These derivative bounds give disc bounds without loss of another logarithm. On a disc in $q$ of radius $\epsilon d_q$ the implicit equation has a holomorphic root differing from its central value $D_0$ by at most $C\epsilon D_0$ for sufficiently small fixed $\epsilon$. To check this, on $|D-D_0|=\eta D_0$ with $\eta$ a small constant, the central equation has modulus at least $\eta(D_0+q_0^2)/2$ by the Taylor series of the logarithm and a simple root. The change from varying $q$ is $O(\epsilon(1+J))$ since $|q-q_0|\le\epsilon/(1+|q_0|)$, $|j-\log D|\lesssim 1+J$ and $|j'|\lesssim p^{-14}$. Use $D_0\ge1+j(q_0)$ and Rouché with $\eta=C\epsilon$. The relative change of (12.5) is then $O(\epsilon)+o(1)$ by its displayed factors, since its central numerator is comparable to $1+J+q_0^2$. Thus integrating the derivative gives an inverse on a disc of radius comparable to $d_q r'(q_0)$ about each real output. The radius function $W_2(1+g_2)(D+q^2)/(1+q^2)$ there is $O(W_2 m)$. The lower bound above proves (12.3) so far. The real derivative estimate in (12.4) holds with $r$ in place of $x$ and $|r|\gtrsim1$ in that region.

### Long retreat

The last retreat is (10.3) with input $r$ now bounded. The disc radii just obtained exceed $p^{-3}$, so all the estimates apply more simply. With the radius just before the run written $W_3(1+g_3)$, $|g_3|\lesssim p^{-20}m$ and $|g_3'|\lesssim p^{-17}m$ on half discs. The equation for the factor $D$ **of (10.3)** differs from $D=1+r^2$ by $O(p^{-20}m+(\log F_*)/F_*)$ on fixed small circles there, on uniformly small discs in $r$. Rouché gives the root with that error. To control its derivative even on the smallest discs, differentiate the equation directly:
$$
 D'(1+r^2/(F_*D))=
 \frac{2r}{1+g_3}-\frac{(1+r^2)g_3'}{(1+g_3)^2}
 -\frac{2r(\log F_*+\log D)}{F_*}.
$$
Hence $x=r/\sqrt D$ has derivative $(1+r^2)^{-3/2}+o(1)$ there. Disc sizes and derivative estimates are preserved up to absolute constants because $r$ stays bounded. Use the last equation of (10.3) for the asserted radius bound. This proves (12.3)–(12.4).

The [locations and final scales](12b-scales.md) finish the construction.
