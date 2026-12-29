# Round 16 · A tilted retreat at half speed

**PROVED by analysis and exact integer inequalities.** For $0<v\le1/2$,
$$
 \boxed{\quad T/d\le U_{16}(v)=\frac{140\,000}{2v}.\quad} \tag{16.1}
$$
The comparison at $v=1/2$ is to $11\,520\,000$ in [round 8](08-upper.md). The main changes are a tilt in each preparatory run, an extra wait, a small change of the sweep axis, and a sharper estimate of the differentiated transport source. The two short integer certificates below use entire closed boxes, without approximating the time evolution of a target or of the sweep. They are not certified in Lean.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| All speeds | $\max(W,D_3,D_R,D_{\rm pow},D_7)$ | $U_2$ | PROVED with QUOTED inputs [round 7](07-lower.md) |
| $0<v\le1/2$ | first row | $U_{16}$, also quoted bounds of [baseline](00-baseline.md) where applicable | PROVED and QUOTED |
| $v=1/2$ | $D_{\rm pow}\simeq33.195803$ | $140\,000$ | PROVED, lower decimal NUMERICAL |
| $v\uparrow1$ | $(C_{15}-o(1))P^2$ | $(V/v)(Cp)^p$ | PROVED [round 15](15-lower.md) and [round 14](14-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

## HEURISTIC selection and attempted refutations

1. A noncentral retreat reduces the peak curvature cost at the far end without creating a fold at the near end (80%). The power in the retreat invariant weights the two ends differently after the landing. A sign change of its derivative would defeat this. It could save a factor of several at half speed.
2. An extra wait after retreat reduces sensitivity to the original radial variation (90%). It leaves the angular spread unchanged. At large wait the angular error still imposes a floor. This tests a factor-ten improvement.
3. A $\|i\|_\infty\le .08$, $\operatorname{Lip}i\le6$ real sweep is possible (75%). Weighted means of the same bounded function have correlated values. A gradient bound on the full source that grows too fast could prevent a bootstrap. This could lower the required preparation by another large factor.
4. The straight-run cancellation by itself reduces the general $p$ analytic cost to $C^p$ (10%). The noncircular example of [round 4](04-upper.md) already defeats a direct estimate from amplitude. The case of a circular arc alone would not settle it.

**NUMERICAL screening.** Low-resolution evaluations of the algebraic expressions from round 8 were used to test the signs of the tilts and the added wait. Several tilts decrease the positive peak but increase a negative peak near the other end, and large changes can lose monotonicity. No sampled values are used in the proof. The estimates are for a whole arc with both limiting endpoints. Two or three labels would not test the derivative bounds. The speed change at the end is used only downwards from $1/2$ and we retain the separate small-speed results.

## PROVED · Sharper real sweep

Use the notation and reconstruction of the [round 8 sweep](08-upper.md). The same time bound $2.1$ for a unit horizontal interval holds with
$$
 \|i\|_\infty\le .080,\qquad \operatorname{Lip}i\le6.
$$
We give the changed estimates in full. They use the same iteration on $0\le a\le1.01$, $w=x-a\ge0$, with $m=.11$ and $L=16$. Thus $h$ is a trial field bounded by $m$ with spatial Lipschitz constant at most $L$, $h_*=h(a,a)$,
$$
 M=2\int_0^1(1-t)h(a+tw,a)\,dt,\qquad
 q=2\int_0^1 t h(a+tw,a)\,dt,\qquad Q=q-M,\quad D=h-q.
$$
Let $B=1-\sqrt{1+h_*^2}/\sqrt{1+M^2}$ with primes in $M$. Put
$$
 A=-2B+3B'Q,\qquad N=AD-B'Q^2+\tfrac12B''Q^3,\qquad U=-B,\quad G=N/w.
$$
Set $G=0$ at the anchor. From $wM_x=Q$, $wQ_x=2D-Q$, $wD_x=wh_x-2D$ we get a.e.
$$
 w^2G_x=Awh_x+\mathcal P,\qquad
 \mathcal P=6B'D^2-9B'QD+6B''Q^2D-3AD+3B'Q^2-3B''Q^3+\tfrac12B'''Q^4. \tag{16.2}
$$
This uses just the product rule and $w^2G_x=wN_x-N$.

For $E=Lw/3\le m$, the round 8 average estimates give $|D|,|Q|,|M-h_*|\le E$. Direct differentiation gives $|B|\le m E$, $|B'|\le1.01m$, $|B''|\le1.01$ and $|B'''|\le10m$. Thus
$$
 |A|\le5.03m E,\qquad |N|\le6.6m E^2,\qquad |\mathcal P|\le43m E^2.
$$
For example the seven terms of $\mathcal P$ cost at most $6.06+9.09+6.06+15.09+3.03+3.03+5m^2$ in these units. For $Lw/3\ge m$ use instead
$$
 |A|\le3m^2,\qquad |N|\le4.5m^3,\qquad |\mathcal P|\le40m^3. \tag{16.3}
$$
Here are details of the finite proof of (16.3). Normalize $a_0=M/m$, $b_0=Q/m$ and reflect $h$ if necessary so $b_0\ge0$. This preserves all three absolute values. We have $-1\le a_0\le1$, $0\le b_0\le1$ and
$$
 (a_0+b_0/2)^2+b_0\le1 .
$$
Indeed the mean of $h(a+tw,a)/m$ on $[0,1]$ is $z=a_0+b_0/2$. For this fixed mean the integral against $4t-2$ is maximized by the function equal to $-1$ before $(1-z)/2$ and $+1$ after it. Subtract the value of the linear weight at the switch and compare pointwise. The integral of that step function against the weight is $1-z^2$.

With $d_0=D/m\in[-1-a_0-b_0,1-a_0-b_0]$ enclose $-2B/m^2$, $B'/m$, $B''$, $m B'''/2$ respectively in
$$
 \frac{[0,1]-a_0^2}{[1,1.013]},\quad
 a_0[.980,1.007],\quad [.940,1.007],\quad [-.061,.061].
$$
The first follows by rationalizing $B$, and the others by the derivative formulas in round 8 with $m=.11$. Check the three normalized expressions on the rectangle just described, bisecting its longer side as necessary and discarding a box when the displayed constraint excludes it. For $N$ it suffices to use the two endpoints of $d_0$. For $\mathcal P$ use its symmetric separately affine extension in $d_0,e_0$ replacing $d_0^2$ by $d_0 e_0$ and $d_0$ by $(d_0+e_0)/2$, and test the four endpoint pairs. Interpolation in each variable bounds the entire square and hence its diagonal. The finite integer test [sweep16.py](certificates/sweep16.py) using the outward rounding rules of [round 8](08b-arc.md) closes 67 boxes including the discarded ones.

For the iteration of round 8 we have $|B|\le m^2/2$, $|U_x|\le1.01m\min(m,Lw/3)/w$ and $w'=U-1$. Thus along a characteristic the absolute speed of change of $w$ is between $.993$ and $1.007$, and its $w$ interval has length at most $1.03$. In particular
$$
 \int |G|\,da \le \frac{m^3}{.993}(3.3+4.5\cdot4),\quad
 \int |G_x|\,da \le \frac{m^2 L}{.993}\left(5.03+3\cdot4+\frac{43+40}{3}\right),
 \quad \int |U_x|\,da\le\frac{1.01m^2}{.993}(1+4). \tag{16.4}
$$
In the first estimate use $6.6m(L/3)^2 w$ up to $w_0=3m/L$ then $4.5m^3/w$. For an interval starting above zero, its portion above $w_0$ costs at most $4.5m^3\log(1+1.03/w_0)$ before dividing by $.993$, and $\log(1+1.03/w_0)<4$. In the second estimate the $A$ term costs the first two terms of the bracket, and $\mathcal P/w^2$ is bounded by $43m(L/3)^2$ to $w_0$ and $40m^3/w^2$ thereafter. The last two estimates also hold for coefficient differences divided by the distance of two ordered characteristics, using the smaller gap, since the spatial derivative majorants are nonincreasing in $w$. All derivative bounds are used via differences, without assuming differentiability along a particular trajectory.

Thus each iterate has sup norm at most $.080+m^3(3.3+18)/.993<.11$ and spatial Lipschitz constant at most
$$
 \left[6+\frac{m^2 L}{.993}\left(17.03+\frac{83}3\right)\right]
 \exp(5.05 m^2/.993)<16 .
$$
The last exponential is below $1.065$, for instance by the Taylor series with a geometric bound on the tail. This proves the bootstrap. For completeness, on two candidate fields the coefficients differ by at most a fixed multiple of the sup norm difference uniformly down to $w=0$. This follows by subtracting the products in $N$, using the bounded first partial derivatives of $B,B',B''$ in $M,h_*$ and retaining one factor $O(Lw)$ from $B,Q,D$ in every term, with ordinary uniform bounds on $w\ge1$. The constant is not needed numerically. The Volterra estimate in round 8 therefore gives a summable factorial bound on successive differences, and the integrated identity (8.1) gives the same moving graph and exact hit law there. The gap reaches zero by $1/.993<1.01$, and $2(1.01)\sqrt{1+m^2}<2.1$. This proves the sharpened lemma.

Continue to [the path, arithmetic and deadline](16b-arc.md).
