# Round 16 · The path and its certificate

**PROVED, continued from [the sweep](16-upper.md).** Use $v=1/2$, $d=1$. Set $R=18$, $N=R^3=5832$, $F=5$. Measure angles from the leftward axis in one fixed transverse orientation. Write $\tau=3/20$, $\omega=6/25$, $c=54/1000$ for three tangent parameters.

| Step | Motion | Duration |
|---|---|---|
| 1 | Straight right | $2$ |
| 2 | Wait | $8/5$ |
| 3 | Along the bearing with half-angle tangent $\tau$ | $2/5$ |
| 4 | Wait | $40$ |
| 5 | Opposite to the bearing with half-angle tangent $\omega$ | $2N/3$ |
| 6 | Wait | $2(F-1)N$ |
| 7 | Along the limiting bearing from parameter $t=-1$ | $2(FN+C_-)$ |
| 8 | Sweep of part A | $\le2.1\cdot9 F R^2$ |

Every moving leg has speed 1. The parameters, bearings, scale, translated coordinates and iteration of step 8 are all specified by the original data. No sensor or target-dependent action is used.

## Exact calculation

Use [the round 8 arc](08b-arc.md) through step 2 with the new wait. On the closed interval $-1\le t\le1$ write
$$
 z_0=(1-t^2)/\sqrt[3]4,\quad q=t\sqrt{1-t^2+t^4/3},\qquad
 P=\tfrac45+\frac{4z_0(1+z_0+z_0^2)}{(1-z_0)(1+2z_0+3z_0^2)} .
$$
The only true labels after step 1 have $-1<t<1$. The other two values are auxiliary endpoints. Use $q_0=(q-\tau)/(1+\tau q)$ and take the unique root $\lambda\in[.75,1]$ of
$$
 \lambda-1-\tfrac13 q_0^2(\lambda^{-3}-1)+(1+q_0^2)/(5P)=0 .
$$
Indeed $P\ge4/5$, and at $.75$ use $(\lambda^{-3}-1)/3\ge1-\lambda$. The derivative is positive. This is the unit-run formula of round 8 in the tilted frame. No hit is possible since the initial range is at least $.8$ and the maximum decrease is $.2$. Set
$$
 Q_0=q_0/\lambda^2,\quad S=20+P\lambda(1+Q_0^2)/(1+q_0^2),\quad
 Q_1=(Q_0+\tau)/(1-\tau Q_0),\quad Q=(Q_1-\omega)/(1+\omega Q_1).
$$
Here $S$ is the range after step 4 and $Q$ is the tangent relative to the axis opposite step 5. All the denominators in the coordinate changes are positive, also checked as part of the interval divisions. The test gives $|Q|<2$ and the speed bounds give $20<S<26$.

Define
$$
 A=S(1-4Q^2/(1+Q^2)),\qquad
 K=Q\left(\frac S{(1+Q^2)(1+A/N)}\right)^{2/3}.
$$
The invariants in round 8 give after step 5 the signed half-angle sine $r/R^2$ and radius $N+C$ with
$$
 r=K(1-4r^2/R^4)^{2/3}(1-r^2/R^4)^{-1/6},\qquad
 C=\frac{A+4r^2/R}{1-4r^2/R^4}.
$$
A negative initial longitudinal component is allowed here. The bearing never coincides with the heading of step 5 because the opposite-axis half-angle tangent is finite and the straight-run equations preserve a nonzero transverse component. A backward axial label only increases in range. Thus the invariant identities are valid throughout. Since $N+A>0$, the final absolute half-angle sine is below $1/2$ and the factor multiplying $K$ is at most 1. For every accepted parameter box the right side on $[-10,10]$ has modulus below 10, which includes at $r=0$ the bound on $|K|$. Thus the physical root is in that interval. Its uniqueness there also follows by sign and decreasing modulus of the factor as $|r|$ increases. The derivative of the defining equation with the right side subtracted is at least 1 at the root by its sign. Step 6 changes the radius to $FN+C$.

Write $r_-=r(-1)$, $C_-=C(-1)$, $a=\sqrt{1-r^2/R^4}$, $a_-=a(-1)$, and
$$
 e=r a_--r_- a,\qquad h_c=a a_-+r r_-/R^4 .
$$
The half-angle sine and cosine after changing to the heading of step 7 are $e/R^2,h_c$, with $h_c>0$. Set
$$
 D=(1+C/(FN))^2 e h_c^3,\qquad
 b=\tfrac32(C-C_-)-2(F+C/N)e^2/R.
$$
Then $D(-1)=b(-1)=0$. The certificate gives $D'_t>1/5$, so $e>0$ for every actual label. Step 7 has no true hit. Its auxiliary endpoint is exactly at contact at the end. The invariant $\sigma^3\eta=F^2R^4D$ and the terminal value $x+\rho/2=b$ in the square-root chart of round 8 give the following equations after rotation by $120$ degrees, with transverse sign as in that round. Use $z=\sqrt D$, $h=b(z^2)/(FR^2 z)$ with its continuous value 0 at $z=0$, and $3u-u^{-3}=2h$ on the positive branch. Define
$$
 X_0=z(u-h+\sqrt3/u),\qquad Y_0=z(\sqrt3(u-h)-1/u),\qquad
 X=X_0+cY_0,\quad Y=Y_0-cX_0 .
$$
The last operation is a rotation and a uniform enlargement. The physical scale for $(X,Y)$ is $FR^2/\sqrt{1+c^2}$. In particular it is at most $FR^2$. Since $b(D)$ is smooth with $b(0)=0$, the curve is smooth in $z$ including at zero. The checks $|h|\le1/10$, $X_z>2$ ensure the specified positive root and a regular graph. The new axis for step 8 is the horizontal axis of this graph.

## Reproducible arithmetic proof

Run both checks with Python 3 from the workspace root, without optimization flags.

~~~text
python -B research/certificates/sweep16.py
python -B research/certificates/half16.py
~~~

The [second checker](certificates/half16.py) uses the integer arithmetic and derivative enclosures of [round 8](08b-arc.md). The only changes to those rules are as follows.

1. Use the equations above in the tilted frames. Keep four Taylor orders in the prefix, including the fourth coefficient from $q'=(1-t^2)^2/\sqrt{1-t^2+t^4/3}$. Tighten the coefficients of $D,b$ through order 3 in descending order using the next order and the mean value theorem. On the final graph only coefficients through order 3 are used.
2. Bound $|d^2 b/dD^2|\le80\,000$ and $D'_t>1/5$ throughout. In the formula $m_1=b/D$, $n_1=(b'-m_1)/D$, where primes are now in $D$, use $|n_1|\le40\,000$ from the integral formula of round 8. The four coefficients of $h$ used are $(z m_1,2b'-m_1,z(2b''-n_1),4D b'''/3+n_1)/(FR^2)$. The global assertions about $D'_t$ and $b''$ are checked on all accepted boxes independently of the subsequent graph test. Thus they can be used first even though the code interleaves the checks.
3. Start at $[-1,1]$ and bisect a box whenever any required interval operation or assertion fails. No box is discarded. The tree must close by depth 19. Each final inclusion applies to an entire closed interval. The final dyadic partition has 681 boxes. Its enclosures, rounded out for display, are

| Quantity | Interval |
|---|---|
| $D$ | $[-.00006,8.66450]$ |
| $b''$ | $[-42900.32343,-2.15833]$ |
| $X$ | $[-.00004,8.93626]$ |
| $i=Y_X+XY_{XX}/2$ | $[-.07997,.07995]$ |
| $9 i_X$ | $[-5.99564,5.79631]$ |

The slight negative lower bounds for $D$ and $X$ can be replaced by zero by monotonicity. The checks also give $|C_-|<100$. Both scripts passed. These are finite integer inequalities with explicitly checked root rounding, separate from any numerical screening or a machine proof of the pursuit model.

## Exact sweep and deadline

The graph's horizontal length in these coordinates is less than 9. Rescaling equally in both coordinates to make that length 1 preserves $i$ and multiplies its derivative by the old horizontal length. Thus [part A](16-upper.md) applies including the limiting endpoint, with the physical time in the table. The proof there and in round 8 constructs the actual trajectories until the first equality and then stops each label. Earlier velocity changes are harmless by continuous dependence of the target law on relative position off zero. The sum is bounded by
$$
 2+8/5+2/5+40+2N/3+2(F-1)N+2(FN+100)+2.1\cdot 9FR^2
 =139\,726<140\,000 .
$$
Restore the initial radius $d$ and use the time factor $1/(2v)$ for $0<v\le1/2$. This proves (16.1).

## Tests, failures and ranking

* **Abandoned** using a much larger wait as the sole improvement. The term $-2(F+C/N)e^2/R$ in $b$ survives in $h$ after division by $F$. More waiting alone does not remove that angular error.
* A tilt large enough to reduce the far-end error further may cost monotonicity of $D$. The proof certifies only the displayed path. No optimality within this family is claimed.
* **HEURISTIC.** The high-speed analytic method still has a $p^p$ loss. Although the ideal arc after a long equal-speed approach lies near a parabola, the nonparabolic remainder must also be swept, and its derivative cost need not behave like that of the ideal arc.

**HEURISTIC ranking.**

1. A superquadratic lower bound, 70%. The arms coincide as limiting trajectories and require two distinct chronological crossings. A quadratic construction would refute this.
2. A half-speed upper bound below $10^4d$, 60%. A sweep estimate in terms of variation or curvature could make the final waits much shorter. A strong fixed-speed lower bound would refute this.
3. C1, $\log(T/d)=O(P)$, 50%. A landing on an interval of nonvanishing longitudinal width with uniform analytic control may suffice. A superexponential lower bound refutes it.
4. C3, universal cubic growth from below, 40%. It requires overcoming the dependence of the analytic estimates on the assumed time budget. A subcubic deadline refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 25%. The present lower and upper estimates still allow either a polynomial or faster growth.

**Most important missing lemma.** Quantify the time or cost required to separate two occurrences of a continuum of near-identical limiting trajectories. Next use the scalar coordinate of round 15 to study changes of radial order.
