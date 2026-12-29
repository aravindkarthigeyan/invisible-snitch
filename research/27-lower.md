# Round 27 · A logarithmic charge for a three-target reversal

**PROVED by analysis and finite integer certificates.** Set $P=1/(1-v)$. The new bound is
$$
 \boxed{\displaystyle\liminf_{v\uparrow1}\frac{T(v)}{dP^2}
       \ \ge\ \frac{379919}{22075}>17.21.} \tag{27.1}
$$
The speed threshold for any fixed loss is uncomputed. This improves the leading coefficient at the quadratic scale. It leaves the exponent open.

| Range | Best lower for $T/d$ | Best upper for $T/d$ | Status |
|---|---|---|---|
| $0<v<1$ | $\max(W,D_3,D_R,D_{21},D_7)$ | $U_2$, also $\exp(CP)$ | PROVED with QUOTED input G1 in [round 21](21-lower.md), $C$ uncomputed |
| $v\uparrow1$ | (27.1) | $\exp(CP)$ | PROVED here and [round 26](26-upper.md) |
| $v=1/2$ | $>36.66$ | $140000$ | PROVED [round 21](21-lower.md) and [round 16](16-upper.md) |
| $v\downarrow0$ | $1+2\pi+(3+4\pi+4G_{\rm Cat})v+o(v)$ | same | PROVED [round 6](06-upper.md) |

## HEURISTIC choices and tests

1. Improve the coefficient beyond 17 using $\log A$ for the preceding chord and $\log r_i$ after the preceding hit, 70%. This preserves the angular square completion and taxes a large excess less heavily on its left side. A loss at the switch or too much slack at nearly opposed bearings would defeat it.
2. Keep the linear charge in [round 23A](23a-turn.md), improve the same coefficient beyond 17 only by optimizing its two angular weights, 25%. The pointwise loss on the witness angle when its radial projection is small tests this. The logarithmic strategy gives a larger margin for the same weights.
3. Any two crossing levels on the two arms require asymptotically different scaled hit times even at critical values of every limiting inverse chart, 20%. The vanishing gradient makes that doubtful. This could remove the exceptional set in [round 25A](25a-determinant.md), with little effect on the measure bound.
4. A quadratic deadline cannot produce a macroscopic common reversal on a continuum of outgoing pairs, 55%. A sequence of turns at one scale could separate a whole family. Excluding that possibility could give a divergent quadratic coefficient.

Similarity preserves all the costs below. Three labels give a local inequality. Two labels alone have no preceding witness and supply no repeated interval of levels. All estimates allow velocity zero, constant velocity, curved runs and arbitrary measurable changes of velocity. There is no claim of a comparable improvement near zero speed.

## PROVED · A replacement for (23.2)

Use all definitions of [round 23A](23a-turn.md), including local units and chronological order $k,i,j$. Assume the same first hypothesis, bounded $(1-v)\tau_i$, and now
$$
 \limsup W<7.26,\qquad \limsup E<1.1264 .
$$
Then
$$
 \liminf\left(\log(1+E)+\frac{19}5\log(W/F_v)\right)\ \ge\ .79. \tag{27.2}
$$
In particular $E\ge0$ by monotonicity of the original cost $C$ in round 23A, here renamed $C_0$. Before $\tau_k$,
$$
 f_v(p_0)\le 1+E/A(0)<2.1264
$$
eventually since $A(0)\ge1-o(1)$. We have $f_1(.37)>2.1264$, so $p_0>.37$ eventually, uniformly there. For the numerical inequality [price27.py](certificates/price27.py) lower bounds the integral defining $\log f_1(.37)$ by $.76$. On each interval $[j/2000,(j+1)/2000]$ replace $x,\sqrt{1-x^2}$ in the increasing two-argument expression $s/(1-xs)$ by the left endpoint and a lower integer square root at the right endpoint, respectively. The positive exponential series through degree 19 suffices.

Choose the interval exactly as in round 23A, first from $q=-\cos\epsilon$ to $\cos\epsilon$ and then possibly shortened at the last antipodal point. Equation (23.3) holds with $7$ replaced by $7.26$. Indeed $\lambda$-length is bounded by $\log(7.26)/\sin^2\epsilon$ and physical length is bounded for fixed $\epsilon$, so on the entire original interval
$$
 r_i\ge (1+\cos\epsilon)/2-o_\epsilon(1),\qquad D/r_i<7.26
$$
for small enough fixed $\epsilon$ and sufficiently late sequence indices. Hence $t_0(q+100/363)\le1$ with $t_0=D/(r_i+r_j)$. All formulas through (23.6) for the geometry hold since $p_0>.37>0$ still selects a principal witness angle. Use on the shortened interval
$$
 C=\begin{cases}
 \log A & t\le\tau_k,\\
 \log r_i & t\ge\tau_k .
 \end{cases}
$$
The two values agree at the switch. On this interval the total increase of $C$ is bounded above by
$$
 \log(1+E)+O(\epsilon^2)+o_\epsilon(1). \tag{27.3}
$$
To see this, the quantity inside the log equals $C_0(t)-(1-v)(t-\tau_k)_+$. Its increase is at most $E$ and its starting value is at least $1-O(\epsilon^2)-o_\epsilon(1)$, even if the switch occurred before the selected interval. We use no monotonicity of the logarithm of the range in time.

Put $s=\sin\beta,\ q=\cos\beta,\ B=-\beta_\lambda$ as in round 23A. Take
$$
 F=s^2 f(q),\quad G=s^2g(q),\quad
 f=.53+.23q+.46q^2+.25q^3,\quad g=.34+.18q+.48q^2-.08q^3 .
$$
Both are positive on the interior after grouping the constant and linear terms, then the quadratic and cubic terms. With derivatives in $\beta$, define
$$
 \mathcal P(B)=\max\left\{\frac{mF^2}2,
  \frac{(m r F-l F' B)^2}{4m}\quad
       ((r,l)=(1,1),(.37,1.30))\right\}.
$$
Then (23.7) holds with this choice of $C,F,\mathcal P$. Before the switch divide (23.6) by $A$ in its expression for the cost derivative. The square completion gives the penalty
$$
 \frac{(m p_0 F - F'B z a_\alpha)^2}{2m(1+z)},
 \qquad a_\alpha=\alpha/\sin\alpha
$$
with continuous value at zero. Maximize first at $z=0,1$ by convexity. At zero the first entry of $\mathcal P$ suffices. At one we have
$$
 0\le a_\alpha\le\frac{\arccos p_0}{\sqrt{1-p_0^2}}
             \le 1+.30\,\frac{1-p_0}{.63}.
$$
Indeed $|\alpha|\le\arccos p_0$, $x/\sin x$ increases on $[0,\pi/2)$, and the middle function is convex in $1-p_0$. Writing $u=\sqrt{(1-p_0)/2}$, it is $(\arcsin u/u)(1-u^2)^{-1/2}$, with a convergent series in $u^2$ of nonnegative coefficients by the binomial formula and integration. At $p_0=.37$ its value is less than $1.30$ since $\cos(1.2)<.37$ and $1.2^2<1.30^2(1-.37^2)$. The cosine upper series through degree eight suffices. The square of an affine function of $(p_0,a_\alpha)$ is convex, so take the four vertices of this trapezoid. Those at $a_\alpha=0$ are covered by the first entry. The other two give exactly the last two entries.

After $\tau_k$, $C_\lambda=m(v-u\cdot e_i)/v$. Replacing $v$ by 1 costs $O_\epsilon(1-v)$ per unit clock time. Then $1-u\cdot e_i\ge Z^2/2$ and completing the square gives exactly the first penalty. Thus, with $\Xi=\log(D f_v(q))$ and $\phi,\beta,M_0$ from (23.4), the calculation of (23.8) gives
$$
 C_\lambda+\tfrac{19}5\Xi_\lambda
 \ \ge\ J(\beta)B+(F\alpha-GM_0)_\lambda-\text{error}, \tag{27.4}
$$
where the integrated error is $o_\epsilon(1)$ for each fixed $\epsilon$. Here we use the scalar inequality proved below. In particular the passage to parameter 1 in the algebra uses $m\ge1-\cos\epsilon$, the bounded clock length, and $1-vqs\ge1/2$.

With no antipodal cut the boundary terms are $O(\epsilon^2)$, and $\int_0^\pi J>.79$. With a cut, write $q=\cos\beta_0$ for its starting value. We have $q\le.73$ by the new bound on $D/r_i$ and $r_i=D(1-q)/2$. Also $r_i\le W/F_v<1.184$ eventually by the argument in round 23A. Thus if the witness is still alive,
$$
 \cos\alpha\ge p_0+\frac{(1-o(1))(1-p_0^2)}{2(1.184)}
 \ge .37+\frac{.8631}{2(1.184)}-o(1)>\cos(.76).
$$
The middle inequality uses monotonicity in $p_0$. The last follows from the cosine upper polynomial of degree four. After the switch $\alpha=0$.

There is also a credit for the skipped part of $\Xi$. Its initial value at the common observation is $\log F_1+o(1)$ since $D(0)=-1/q(0)\to1$. At the cut it has gained at least
$$
 \log\frac{2 f_1(q)}{(1-q)F_1}-O(\epsilon^2)-o_\epsilon(1)
$$
by the lower bound on $r_i$ and uniform convergence of $f_v$. The derivative in $q$ of the logarithm is $(1-s)/((1-q)(1-qs))$. Since $1-s\ge q^2/2$, this is at least $q^2/6$ on the negative side and $q^2/2$ on the positive side. Integration from $-1$ and multiplication by $19/5$ gives the extra term
$$
 E_0(q)=\frac{19}{90}\left(1+\min(q,0)^3+3\max(q,0)^3\right).
$$
Consequently the lower expression in the cut case, up to the stated errors, is
$$
 \int_0^{\beta_0}J+G(\beta_0)(\pi-\beta_0)-.76F(\beta_0)+E_0(q)>.79.
$$
Integration is valid with arbitrary backtracking by the primitive argument of round 23A. The total available increase of $\Xi$ is at most $\log(W/F_v)$. Combine with (27.3), take the liminf, and let $\epsilon\downarrow0$ to obtain (27.2).


### PROVED · Integer certificate for (27.4)

Apply the full reduction of [round 23B](23b-certificate.md) to the first inequality of (23.9), with $5$ replaced by $19/5$, the new domain $t_0(q+100/363)\le1$, and the present $F,G,\mathcal P$. In the tests for the two squared penalties use $r=1,l=u_1$ and $r=.37,l=1.30u_1$, respectively, where $u_1=F'/s$. All other formulas hold verbatim by expanding these squares. In particular the linear velocity norm includes the factor $\sqrt{1-t_0^2}$ in the mixed term. This controls every $|u|\le1$.

For $x=\tan(\beta/2)$ on $q\ge0$, $x=\cot(\beta/2)$ otherwise, subdivide $[0,1]$ into 1024 equal closed subintervals. On subinterval $a$, indexed from zero, take $J=s^2 R$ with $R$ the entry of [turn27.rs](certificates/turn27.rs) at $a$ for positive sign or $1024+a$ for negative sign, divided by $10000$. Either value is allowed at a shared endpoint. The integer certificate uses the outward fixed-point arithmetic of round 23B, including the two arctangent halvings, the enclosing alternating series, subdivision in $x,y$ and 16 subintervals per entry for the two integral tests. Use $1.5+q$ for the lower bound on $\pi-\beta$ on the positive side, and $s$ on the negative side. Add $E_0$ to each partial test on boxes reaching $q\le.73$. In particular no assumption that $J$ is nonnegative is made.

With overflow checks enabled, 1,263,138 leaves passed, with $2^{36}\int_0^\pi J$ between 54,878,548,120 and 54,890,544,137 and the scaled lower bound for the antipodal test 54,870,903,946. Both lower endpoints exceed $.79\cdot 2^{36}$.

## PROVED · From the turn to the circle

Use the limiting chronological graph in [round 25](25-lower.md) without change. For every decrease (25.3) holds with $c_d=.35,\ g_d=8.784$ by [price27.py](certificates/price27.py) and (19.3). All 16,384 pieces pass, with final value $1207352631691/137438953472>8.784$.

In (25.4) take $h=7.26$. For zero drop use the rising slope, and for $k=0$ the dual inequality suffices since $g_d>h$ and $c_d<1$. In every other case assume failure and take the normalized $e,W$ and approximating triples exactly as in the proof of (25.4). Thus $e\ge0$, $W\ge F_1>6.1336$, and $e+W<h$. In the approximating triples the normalized $E,W$ converge to these fixed numbers. In particular $e<1.1264$, so (27.2) applies. But weighted arithmetic-geometric means, with $r=19/5$, give
$$
 \log(1+e)+r\log(W/F_1)
 \ \le\ (1+r)\log\frac{1+h}{1+r}+r\log\frac r{6.1336}<.79 .
$$
The strict comparison follows on multiplying by five and exponentiating. The script checks
$$
 \left(\frac{1+h}{1+r}\right)^{24}(r/6.1336)^{19}
 < \sum_{a=0}^{19}\frac{(79/20)^a}{a!}.
$$
This contradiction proves the three-point inequality at every fixed positive drop. All limits are taken with this drop fixed.

Now (25.5) and (25.6) apply with $A_0=8.26,\theta=200/883$. The length of the doubly covered levels approaches at least 2 as the endpoint and measure losses tend to zero. Consequently the coefficient is at least $2(1+A_0-c_dA_0\theta)=379919/22075$. This proves (27.1). The compactness argument is applied to successful paths approaching the infimum. It requires no optimal path attaining it.

## Referee checks and HEURISTIC outlook

* **Abandoned.** Estimating the entire witness cost by the change of $\log r_i$ from the preceding hit to the hit of $i$ would meet a singular endpoint. The logarithmic comparison is confined to the turn while $r_i$ is bounded below. Formula (27.3) handles a switch before its start.
* **Abandoned.** Ignoring the sign change at antipodality would invalidate the use of the signed angle over the selected interval. The last cut with its skipped cost is part of the proof.
* **Unresolved.** Improving this constant by more weights cannot establish divergence of the quadratic coefficient without a further obstruction to splitting.

1. $T/(dP^2)\to\infty$, 75%. A bounded quadratic family with a consistent splitting rule would refute it. This is the largest plausible immediate lower gain.
2. A subexponential upper $\log(T/d)=o(P)$, 45%. It would improve C1 and rule out C2. An exponential lower bound would refute it.
3. C3, $T/d\ge cP^3$, 45%. It would improve the exponent by one. A subcubic path would refute it.
4. C2, $\log(T/d)=\Theta(P)$, 35%. A matching lower bound would settle the order of the logarithm. A subexponential construction would refute it.

**Most important missing lemma.** Relate the separation history of paired material arms to the time needed to split a continuum of levels. The next upper round tests whether the sweep can exploit analytic continuation in a wider range of arguments and avoid an exponential cost.
