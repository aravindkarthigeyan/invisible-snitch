# Round 8 · The algebraic arc and the deadline

**PROVED, continued from [the half-speed sweep](08-upper.md).** Take $d=1$, $v=1/2$, $R=160$, $N=R^3$. All runs have speed 1. All angles use a consistent transverse orientation. This is a separate construction from round 2.

## Preparation

Run right for time 2, wait 1, run left for $9/40$, wait 48, then run right for $2N/3$. In the coordinates pointing left, a signed half-angle tangent $q$ and radius $P$ just before the short leftward run are parametrized by $-1<t<1$:
$$
 z=(1-t^2)/\sqrt[3]4,\quad q=t\sqrt{1-t^2+t^4/3},\quad
 P=\tfrac12+\frac{4z(1+z+z^2)}{(1-z)(1+2z+3z^2)} .
$$
These follow from [round 2's first-stop formula](02-upper.md) with $3q^2=1-4z^3$, after cancelling common factors. Only the first label has been caught. The two endpoints are auxiliary limits after waiting and the radius of every survivor is between $1/2$ and $4.5$.

Let $\lambda$ be the unique solution in $[.775,1]$ of
$$
 \lambda-1-\tfrac13 q^2(\lambda^{-3}-1)+9(1+q^2)/(80P)=0 .
$$
The derivative is $1+q^2\lambda^{-4}\ge1$, and at the left endpoint use $(\lambda^{-3}-1)/3\ge1-\lambda$ to get a nonpositive value. By the straight-run formula with $\lambda=E^{-1/2}$, the new tangent is $Q=q/\lambda^2$. The radius after the next wait is
$$
 S=24+P\lambda(1+Q^2)/(1+q^2).
$$
Even the axial label at $q=0$ has positive range throughout the short run. We have $|Q|<1$, $24<S<29$ by the speed bound during the short run.

Write $\rho$ for range, $s$ for the signed sine of the half-angle from the leftward axis and $x$ for the corresponding longitudinal coordinate. During the retreat to the right, $2x-\rho=\rho(1-4s^2)$ increases at rate $3/2$, and $\rho^2 s^3\sqrt{1-s^2}$ is constant. These identities follow from the square-root chart of round 2, with $\sigma$ growing at rate $3/2$ and $\eta$ shrinking at rate $1/2$ in the auxiliary clock. The whole front has $x>0$ at the start and $x$ increases. Define
$$
 A=S(1-4Q^2/(1+Q^2)),\qquad
 K=Q\left(\frac{S}{(1+Q^2)(1+A/N)}\right)^{2/3}.
$$
At the end write $s=r/R^2$ and $\rho=N+C$. Then
$$
 r=K (1-4r^2/R^4)^{2/3}(1-r^2/R^4)^{-1/6},\qquad
 C=\frac{A+4r^2/R}{1-4r^2/R^4}.
$$
Indeed $2x-\rho=N+A>0$ so $|s|<1/2$ and the factor after $K$ is at most 1. Thus $|r|<10$ since $|A|\le87$, $S<29$, $|Q|<1$. The right side has derivative of magnitude at most $.001$ on $[-10,10]$ by differentiation. These formulas describe smooth functions on the entire closed parameter interval. The first is odd in $t$, the second even.

## Run along the limiting negative bearing

Let $r_m=r(1)$, $C_m=C(1)$, $P_e=N+C_m$. Turn the axis toward the bearing at $t=-1$. Write
$$
 a=\sqrt{1-r^2/R^4},\quad a_m=\sqrt{1-r_m^2/R^4},\quad
 e=r a_m+r_m a,\quad h_c=a a_m-r r_m/R^4.
$$
The half-angle sine and cosine are now $e/R^2,h_c$. With
$$
 D=(1+C/N)^2 e h_c^3,\qquad
 b=\tfrac32(C-C_m)-2(1+C/N)e^2/R
$$
we have $D(-1)=b(-1)=0$. Below we prove $D'(t)>1$. Thus $e>0$ for all actual labels. Run toward the new axis for time $2P_e$. Before this run the invariant $\sigma^3\eta$ in the new square-root coordinates is $R^4 D$, because it equals $\rho^2\sin(\theta/2)\cos^3(\theta/2)$. During the run $x+\rho/2$ decreases at rate $3/4$, ending at $b$. Every actual label has nonzero transverse coordinate throughout, and the auxiliary origin is reached at the prescribed time.

Regard $b$ as a function of $D$. At the end write $z=\sqrt D$, $h=b(z^2)/(R^2 z)$ extended by zero, and $\sigma^2=R^2 z u$. Then $3u-u^{-3}=2h$ from the two invariants. This equation is strictly increasing in $u>0$, with the required branch in $[.7,.9]$ when $|h|\le.1$. In coordinates divided by $R^2$, rotate the axes through $120^\circ$ to get
$$
 X=z(u-h+\sqrt3/u),\qquad Y=z(\sqrt3(u-h)-1/u).
$$
In fact the unrotated coordinates were $2z(h-u),2z/u$. The new arc is smooth up to $z=0$ by the smoothness of $b$ in $D$.

## Finite integer inequalities

The following bounds use [half.py](certificates/half.py). This section specifies a reproducible finite arithmetic proof. Each test is a rational inequality on a **whole closed interval**, including both endpoints. There is no time discretization, floating point, or inference from errors observed in sample solutions.

| Quantity | Enclosure used |
|---|---|
| $D'_t$, $D$ | $D'_t>1$, $0\le D\le12$ |
| $b''$ in the $D$ coordinate, $C_m$ | $\vert b''\vert \le30$, $\vert C_m\vert <100$ |
| $h$, $X'_z$, $X$ | $\vert h\vert \le1/10$, $X'_z>2$, $0\le X<11$ |
| $i=Y_X+X Y_{XX}/2$ | $\vert i\vert <.032$ |
| $i_X=(3Y_{XX}+X Y_{XXX})/2$ | $11 \vert i_X\vert <20$ |

Here is the checking algorithm with all rounding and derivative rules. Execute `python -B research/certificates/half.py` from the workspace.

* Take the 4096 boxes $[k,k+1]/2048$, $-2048\le k<2048$. Represent enclosures by integer endpoints in units of $2^{-72}$. Add and negate exactly. For products use the four endpoint products, rounding the minimum down and maximum up. Reciprocals are used only for strictly positive intervals, reversing endpoints and rounding out. For a power $x^{n/k}$ with $0<n\le k$, at an endpoint $x=j/W$ take the integer floor root of $j^n W^{k-n}$, $W=2^{72}$, and add 1 at an upper endpoint. The floor check is the pair of integer power inequalities in the code. Decimal display rounds out at $10^{-5}$ and is unused by the checks.
* Propagate Taylor coefficients of orders 0 through 3 at **every** point in each box. For products use convolution. For reciprocals use the convolution equal to 1. For $y=x^{r/s}$ use
$$
 sn x_0 y_n=\sum_{j=1}^n ((r+s)j-sn)x_j y_{n-j}
$$
by $sxy'=ryx'$. To tighten $q$, use $q'=(1-t^2)^2/\sqrt{1-t^2+t^4/3}$ and the mean value theorem from the midpoint. Higher coefficients follow by dividing derivative coefficients by their new index.
* For a smooth scalar equation $F(y)=0$ with a known root in $I$, six times replace $I$ by its intersection with $m-F(m)/F_y(I)$, where $m$ is a dyadic midpoint. This is mean value enclosure with the parameters kept in their boxes. For $r$ instead intersect with the image of $I$ under the displayed fixed point equation four times. For $\lambda,r,u$ the order-$n$ unknown enters $[F]_n$ linearly with coefficient $F_y$. Set that unknown to zero, then take $-[F]_n/F_y$ for the coefficient. For $r$ the derivative of $r-\operatorname{rhs}$ is
$$
 1+\operatorname{rhs}\,\frac{r}{3R^4}\left(\frac{16}{1-4r^2/R^4}-\frac1{1-r^2/R^4}\right).
$$
* For $D,b$ tighten the lower Taylor coefficients in descending order by intersecting with the midpoint enclosure plus $(n+1)$ times the next coefficient times the box displacement, by the mean value theorem. Test $D'_t>1$ on each box before dividing. Nonnegativity of $D$ then follows from its initial zero. For a function $y(x)$ given parametrically, the first three derivatives are
$$
 p_1=y_1/x_1,\quad p_2=2(y_2-p_1x_2)/x_1^2,\quad
 p_3=6(y_3-p_1x_3-p_2 x_1x_2)/x_1^3
$$
by comparing Taylor coefficients. Use these for $b(D)$, then check the bound on $b''$ **globally** before proceeding.
* Put $m=b(D)/D$, $n=(b'(D)-m)/D$ with continuous limits at zero. As $n=\int_0^1 t b''(tD)\,dt$, $|n|\le15$. Enclose $m$ by $b'-Dn$, tightening both by division when the box excludes zero. The Taylor coefficients of $h$ in $z$, multiplied by $R^2$, are
$$
 (z m,\ 2b'-m,\ z(2b''-n),\ 4D b'''/3+n).
$$
They follow by differentiating $b(z^2)/z$. Check $|h|$, solve for $u$, form $X,Y$, check $X'_z$ and use the same parametric rule for $Y(X)$.

**Reproduction result.** The integer checks passed. Some stronger enclosures, with endpoints displayed in units of $10^{-5}$, were $[-2534945,92169]$ for $b''$, $[0,971225]$ for $X$, $[-102,3187]$ for $i$, and $[-112731,139163]$ for $i_X$. These are computer-assisted integer inequalities. The checker is not certified in Lean. The analytic proof above and [the sweep](08-upper.md) identify the precise inequalities on which this particular deadline depends.

## Deadline and checks

Scale the rotated graph by its horizontal length $\ell=X_{\rm end}\in(0,11)$ to unit length, scaling both axes equally. The transformed slope is invariant under this scaling and its derivative is multiplied by $\ell$. The sweep lemma applies, starting at the auxiliary endpoint. Undo the scaling and rotation. The unit-speed path has duration at most
$$
 2+1+9/40+48+2N/3+2(N+100)+2.1\cdot11 R^2 <11\,520\,000.
$$
Time dilation by $1/(2v)$ and spatial scaling by $d$ finish the proof. All poses, coordinates, implicit roots and the sweep iteration depend on the initial continuum and known speed only. No label is caught twice in the argument. The first stage excludes the already-caught label, positive transverse coordinate prevents premature contact on the last run, and the sweep covers the whole closed graph including extra limiting positions. The target equation holds across joins before each hit by continuity, regardless of a corner in Harry's path.

**Abandoned.** A direct retreat immediately after first capture would set the new transverse invariant to zero both at the antipode and in the limits at the first label. It cannot implement the strictly increasing invariant used here. An initial trial cutoff of $.03$ was also unnecessary. The integer enclosure fits $.032$ and the bootstrap has that much slack. This gives no obstruction at $.03$ for another path.

**HEURISTIC ranking.**

1. A universal superquadratic lower bound $T/(dP^2)\to\infty$, $P=1/(1-v)$, 60%. A quadratic strategy with persistent turning would refute it. This would exclude C5.
2. C1, $\log(T/d)=O(P)$, 50%. A controlled preparation with no small complex layer in the final parameter could prove it. A superexponential lower bound refutes it.
3. C3, $T/d\ge cP^3$, 40%. This needs a cost for many turns or for an inability to unfold the high front. A subcubic strategy refutes it.
4. A polynomial strategy, 20%. One would have to exploit structure unavailable to a generic graph transform. A superpolynomial lower bound refutes it.
5. C2, $\log(T/d)=\Theta(P)$, 25%. Both a polynomial strategy and a superexponential lower bound refute it.

**Most important missing lemma.** Find an obstruction to the high-front approximation of round 5 valid for arbitrary velocity histories. The next lower round examines that approximation in coordinates co-moving with a reference target.
